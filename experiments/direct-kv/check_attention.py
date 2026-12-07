#!/usr/bin/env python3
"""Recheck bounded attention on the direct-publication executable and its actual caller."""

import argparse
import hashlib
import json
import os
import tempfile
from pathlib import Path

from check_numerical import ROOT, DECODER, bind, changed, require, fp_bridge
from attention_caller import inspect
from attention_lanes import run as lane_proof
from attention_records import groups
from softmax_relocation import simulation
from check_attention_scores import discharge, domain, shape
from check_decoder import integration
from check_large_zero import solve
from check_softmax import SOURCE_DIGESTS, numerical_blocks, strict_folds
from kv_lifetime_machine import decoded
from softmax_frame import exp_paths, frame_cuts
from transition import bv


FRAMED = "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"


def memory_geometry(solver):
    # The caller stores the ninth argument at its own SP. The callee's 288
    # private bytes are below it. Cache is an independent allocation; query,
    # score scratch, output and metadata occupy fixed subregions of the decoder.
    setup = """(set-logic QF_LIA)
(declare-const d Int)(declare-const s Int)(declare-const c Int)(declare-const cap Int)
(declare-const t Int)(declare-const h Int)(declare-const l Int)(declare-const i Int)
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b)(<= (+ b m) a)))
(define-fun whole ((a Int)(n Int)) Bool (and (<= 0 a)(< (+ a n) 18446744073709551616)))
(define-fun span () Int (* cap 229376))
(assert (and (<= 1 cap)(<= cap 2048)(<= 0 t)(< t cap)(<= 0 l)(< l 28)(<= 0 h)(< h 16)
 (<= 0 i)(< i 128)(= (mod s 16) 0)(whole (- s 288) 1200)(whole d 69736)(whole c span)
 (sep (- s 288) 1200 d 69736)(sep (- s 288) 1200 c span)(sep d 69736 c span)))
(define-fun key () Int (+ c (* 4 (+ (* 2048 (+ (* t 28) l)) (* 128 (div h 2)) i))))
"""
    regions = [
        ("meta", 24, 65),
        ("query", 8296, 8192),
        ("out", 24680, 8192),
        ("work", 61544, 8192),
    ]
    goals = {}
    for i, (name, off, n) in enumerate(regions):
        addr = f"(+ d {off})"
        goals[name + "_within_decoder"] = (
            f"(and (<= d {addr})(<= (+ {addr} {n}) (+ d 69736))(sep {addr} {n} c span)(sep {addr} {n} (- s 288) 296))"
        )
        for other, off2, n2 in regions[i + 1 :]:
            goals[name + "_separate_from_" + other] = (
                f"(sep {addr} {n} (+ d {off2}) {n2})"
            )
    goals.update(
        {
            "both_history_words_in_cache": "(and (<= c key)(<= (+ key 4096 4) (+ c span)))",
            "ninth_argument_after_private_frame": "(sep (- s 288) 288 s 8)",
            "projection_output_preserved_buffers": "(and (sep (+ d 32872) 4096 (+ d 24680) 8192)(sep (+ d 32872) 4096 (+ d 61544) 8192))",
        }
    )
    answers = solve(
        solver,
        setup
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
        ),
    )
    require(answers == ["sat"] + len(goals) * ["unsat"], "candidate memory geometry")
    nonzero = solve(
        solver,
        domain() + f"(check-sat)(assert (= (bvadd pos {bv(1)}) {bv(0)}))(check-sat)",
    )
    require(
        nonzero == ["sat", "unsat"], "changed zero-length softmax guard is reachable"
    )
    return list(goals) + ["softmax_nonempty"]


def unchanged_saves(code, pc):
    # Execute the arithmetic blocks over arbitrary incoming register words.
    # D8..D15 carry the head constants, and all unchanged GPRs carry record
    # and destination state across the native dot and value arithmetic.
    from attention_lanes import state
    from attention_path import Ptr

    def fixed(s, allowed):
        before = list(s.x)
        fp = [q.copy() for q in s.q]
        if allowed == {8, 13, 14}:
            s.step({pc + 0x290}, [True] * 15 + [False])
        else:
            s.step({pc + 0x70C})
        return (
            all(s.x[i] == before[i] for i in range(31) if i not in allowed)
            and s.q[8:16] == fp[8:16]
        )

    d = state(code, pc, 0x238)
    d.x[8], d.x[13], d.x[14] = Ptr("krow", 16), Ptr("qrow", 16), 128
    v = state(code, pc, 0x548)
    v.x[10], v.x[11] = Ptr("outrow"), Ptr("vrow")
    require(
        fixed(d, {8, 13, 14}) and fixed(v, set()),
        "lost live register in attention arithmetic",
    )


def controls(old, op, new, np, step, spc, sqrt, matrix, solver):
    def alter(code, off, mask, val):
        w = int.from_bytes(code[off : off + 4], "little")
        return changed(code, off, (w & ~mask) | val)

    out = {}
    for name, blob, scope, claim in [
        (
            "adjacent_heads_no_longer_share_keys",
            alter(new, 0x178, (63 << 16) | (63 << 10), (57 << 16) | (56 << 10)),
            "head_setup",
            "value_group",
        ),
        (
            "switch_value_half",
            alter(new, 0x4D8, 63 << 16, 53 << 16),
            "first_value",
            "first_value_address",
        ),
        (
            "return_failure_after_last_head",
            changed(new, 0x71C, 0x52800060),
            "return",
            "success",
        ),
    ]:
        res = discharge(groups(blob, np, sqrt), solver, (scope, claim))
        require(
            res == {scope: {claim: "sat"}}, f"surviving routing mutation {name}: {res}"
        )
        out[name] = scope + "." + claim
    for name, blob, want in [
        ("omit_infinity_reload", changed(new, 0x30C, 0xD503201F), "unmatched W13 used"),
        (
            "reverse_score_subtraction",
            alter(new, 0x310, (31 << 5) | (31 << 16), (1 << 5) | (2 << 16)),
            "mismatch",
        ),
        (
            "take_wrong_denominator_lane",
            alter(new, 0x448, 31 << 16, 3 << 16),
            "mismatch",
        ),
    ]:
        try:
            simulation(old, op, blob, np)
        except ValueError as exc:
            if want == "mismatch":
                require(
                    "unmatched instruction bits" in str(exc)
                    or "softmax operands differ" in str(exc),
                    str(exc),
                )
            else:
                require(want in str(exc), str(exc))
        else:
            raise ValueError("surviving softmax mutation " + name)
        out[name] = want
    for name, off, mask, val, group, claim in [
        (
            "wrong_attention_layer",
            0x12F0,
            31 << 16,
            21 << 16,
            "last_layer_publication",
            "native_arguments",
        ),
        (
            "projection_reads_work_instead_of_output",
            0x1320,
            31 << 16,
            25 << 16,
            "output_matrix",
            "caller_arguments",
        ),
    ]:
        bad = alter(step, off, mask, val)
        res = inspect(decoded(bad, spc), spc, np, matrix, solver, (group, claim))
        require(res == {group: {claim: "sat"}}, name)
        out[name] = group + "." + claim
    return out


def run(framed, elf, solver, verus, negative):
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        old_layout = json.loads((DECODER / "attention-layout.json").read_text())
        integration.bind_code(framed, d, FRAMED, old_layout)
        old = (d / "attention.bin").read_bytes()
        op = int(old_layout["attention"]["pc"], 16)
        digest, e, r = bind(elf, d)
        new = r["attention"]
        pc = int(e["attention"]["pc"], 16)
        sqrt = int(e["sqrtf"]["pc"], 16)
        matrix = int(e["matvec"]["pc"], 16)
        spc = int(e["model_step"]["pc"], 16)
        for name, sha in SOURCE_DIGESTS.items():
            require(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == sha,
                "different clean source: " + name,
            )
        strict_folds(verus, d)
    # Re-derive the historical softmax under its original entry conditions; the
    # product graph transports each instruction, score-array effect and branch.
    numerical_blocks(old)
    frames = discharge({"softmax_frame": frame_cuts(old)}, solver)
    g = discharge(groups(new, pc, sqrt), solver)
    calls = inspect(decoded(r["model_step"], spc), spc, pc, matrix, solver)
    for checks in (frames, g, calls):
        require(
            all(v == "unsat" for props in checks.values() for v in props.values()),
            f"false native cut {checks}",
        )
    unchanged_saves(new, pc)
    ranks = shape(solver)
    require(
        ranks[-1] == "ninth_argument_above_local_frame",
        "unexpected historical frame contract",
    )
    return {
        "elf_sha256": digest,
        "framed_sha256": FRAMED,
        "attention_sha256": e["attention"]["sha256"],
        "source_sha256": SOURCE_DIGESTS,
        "source_fold_obligations": 7,
        "old_exp_paths": exp_paths(old),
        "old_softmax_frame": frames,
        "softmax_simulation": simulation(old, op, new, pc),
        "native_head_and_record_cuts": g,
        "score_and_value_lanes": lane_proof(
            new, r["sqrtf"], pc, solver, negative, changed
        ),
        "caller": calls,
        "candidate_geometry": memory_geometry(solver),
        "history_and_head_induction": ranks[:-1],
        "fp": fp_bridge(solver),
        "mutations": controls(
            old, op, new, pc, r["model_step"], spc, sqrt, matrix, solver
        )
        if negative
        else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("framed", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(
        json.dumps(run(a.framed, a.candidate, a.solver, a.verus, a.controls), indent=2)
    )
