#!/usr/bin/env python3
"""Check the selected decoder's output projection, residual addition, and FFN RMSNorm return."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_attention_scores import run as attention
from check_decoder import HERE, IMAGES, ROOT, integration
from check_matvec import discharge as matvec
from check_matvec import loop_geometry
from check_norm_body import prove as normalize
from check_norm_call import LAYER_END, WEIGHTS
from norm_call_path import STEP
from output_projection import (
    HIDDEN,
    MAT_DECL,
    NEXT_NORM_WEIGHTS,
    NORM_RETURN,
    OUT,
    OUTPUT_WEIGHTS,
    PROJECTED,
    core,
    discharge,
    residual,
)


def shape(solver):
    domain = """(set-logic QF_LIA)
(declare-const obj Int)(declare-const model Int)(declare-const sp Int)(declare-const cache Int)
(declare-const cap Int)(declare-const r Int)(declare-const g Int)(declare-const lane Int)
(declare-const j Int)(declare-const p Int)(declare-const byte Int)
(define-fun ok ((a Int)(n Int)) Bool (and (<= 0 a) (< (+ a n) 18446744073709551616)))
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
(assert (and (<= 0 r) (< r 1024) (<= 0 g) (< g 256) (<= 0 lane) (< lane 8)
 (<= 0 j) (< j 128) (<= 0 p) (< p 1024) (<= 0 byte) (< byte 2)
 (<= 1 cap) (<= cap 2048) (ok obj 69736) (ok model 1192099840)
 (ok (- sp 304) 8880) (= (mod sp 16) 0) (ok cache (* 229376 cap))
 (sep obj 69736 (- sp 304) 8880) (sep model 1192099840 (- sp 304) 8880)
 (sep model 1192099840 obj 69736) (sep cache (* 229376 cap) obj 69736)
 (sep cache (* 229376 cap) (- sp 304) 8880) (sep cache (* 229376 cap) model 1192099840)))
(define-fun index () Int (+ (* 2048 r) (* 8 g) lane))
(define-fun covered ((n Int)) Bool (< p (* n 8)))
"""
    o = lambda off: f"(+ obj {off})"
    m = lambda off: f"(+ model {off})"
    s = lambda off: f"(+ sp {off})"

    def sep_(a, n, b, k):
        return f"(sep {a} {n} {b} {k})"

    def every(a, n, disjoint):
        return "(and " + " ".join(sep_(a, n, b, k) for b, k in disjoint) + ")"

    matrix = m(OUTPUT_WEIGHTS)
    prefix = [
        (s(272), 8192),
        ("sp", 8),
        (s(-304), 304),
        ("cache", "(* 229376 cap)"),
        (o(48), 8),
        (o(80), 8),
        (o(61544), 8192),
        (o(OUT), 8192),
    ]
    goals = {
        "saved_descriptors_survive_kv_and_attention": every(s(224), 24, prefix),
        "projection_pointer_survives_kv_and_attention": every(s(144), 8, prefix),
        "original_hidden_survives_prefix": every(
            o(HIDDEN),
            4096,
            [
                (o(4200), 4096),
                (o(8296), 8192),
                (o(16488), 4096),
                (o(20584), 4096),
                *prefix,
            ],
        ),
        "output_projection_shape": "(and (= (* 8 256) 2048) (= (* 16 256) 4096) (= (* 4096 1024) 4194304))",
        "source_bf16_address": f"(= (+ {matrix} (* 2 index) byte) (+ model {WEIGHTS} (* 2 (+ 4195328 (* r 2048) (* 8 g) lane)) byte))",
        "weights_in_approved_layer": f"(and (<= {m(WEIGHTS)} (+ {matrix} (* 2 index) byte)) (< (+ {matrix} (* 2 index) byte) {m(LAYER_END)}))",
        "matvec_result_disjoint": every(
            o(PROJECTED),
            4096,
            [
                (o(OUT), 8192),
                (matrix, 4194304),
                (s(-16), 16),
                (s(224), 24),
                (o(HIDDEN), 4096),
            ],
        ),
        "matvec_spills_disjoint": every(
            s(-16), 16, [(o(OUT), 8192), (matrix, 4194304), (s(224), 24)]
        ),
        "all_residual_sources_intact": every(o(HIDDEN), 4096, [(o(PROJECTED), 4096)]),
        "residual_extents": "(and (<= 0 (* j 32)) (<= (+ (* j 32) 32) 4096) (<= (+ (* j 8) lane) 1023))",
        "countdown": "(and (= (- (- 1024 (* 8 j)) 8) (- 1024 (* 8 (+ j 1)))) (= (= (- 1024 (* 8 j)) 8) (= j 127)))",
        "one_write_each": "(and (not (covered 0)) (covered 128) (= (covered (+ j 1)) (or (covered j) (and (<= (* 8 j) p) (< p (* 8 (+ j 1)))))))",
        "norm_inputs_and_scratch": every(
            o(4200),
            4096,
            [
                (o(HIDDEN), 4096),
                (m(NEXT_NORM_WEIGHTS), 2048),
                (s(272), 24),
                (s(-64), 64),
            ],
        ),
        "norm_spills_disjoint": every(
            s(-64), 64, [(o(HIDDEN), 4096), (m(NEXT_NORM_WEIGHTS), 2048), (s(272), 24)]
        ),
        "norm_in_approved_layer": f"(and (<= {m(WEIGHTS)} {m(NEXT_NORM_WEIGHTS)}) (<= (+ {m(NEXT_NORM_WEIGHTS)} 2048) {m(LAYER_END)}))",
    }
    results = discharge(domain, [], goals, solver)
    if set(results.values()) != {"unsat"}:
        raise ValueError(f"geometry failed {results}")
    return results


def mutants(step, norm, solver):
    from check_norm_call import declared
    from output_projection import post_attention

    rows = {}
    for label, pc, op, group, claim in [
        ("wrong_attention_width", 0xB3F05C, 0x52808002, "output_call", "exact_abi"),
        ("truncate_output_rows", 0xB3F060, 0x52804004, "output_call", "exact_abi"),
        (
            "use_other_residual_input",
            0xB3F06C,
            0xAA1703E8,
            "output_call",
            "residual_entry",
        ),
        (
            "divide_residual_rank_by_four",
            0xB3F080,
            0xF100114A,
            "residual",
            "rank_and_end",
        ),
        (
            "project_from_wrong_lane",
            0xB3F084,
            0x4E23D400,
            "residual",
            "all_eight_addends_and_stores",
        ),
        (
            "repeat_first_hidden_vector",
            0xB3F088,
            0x4E23D401,
            "residual",
            "all_eight_addends_and_stores",
        ),
        (
            "overwrite_first_hidden_vector",
            0xB3F090,
            0x3C868101,
            "residual",
            "all_eight_addends_and_stores",
        ),
        ("skip_input_pair", 0xB3F074, 0xACC20EC1, "residual", "both_cursors"),
        (
            "wrong_norm_weight_offset",
            0xB3F150,
            0x52814028,
            "post_attention_norm",
            "next_scale_slice",
        ),
        ("short_norm_output", 0xB3F170, 0x52804004, "post_attention_norm", "exact_abi"),
    ]:
        alt = bytearray(step)
        struct.pack_into("<I", alt, pc - STEP, op)
        if group == "residual":
            z, g = residual(alt)
            answer = discharge(MAT_DECL, z.defs, {claim: g[claim]}, solver)
        else:
            # Reuse the checked startup/domain, but run the modified live call
            # setup. Each caller alteration has a witness under its real inputs.
            props = post_attention(alt, norm, solver)[group]
            answer = discharge(declared(), [], {claim: props[claim]}, solver)
        if answer != {claim: "sat"}:
            raise ValueError(f"undetected instruction mutation {label}")
        rows[label] = claim
    from output_projection import provenance

    for label, pc, op in [
        ("source_weight_slice_shifted", 0xB3E490, 0x72A01028),
        ("source_matrix_truncated", 0xB3E488, 0x52A00409),
    ]:
        alt = bytearray(step)
        struct.pack_into("<I", alt, pc - STEP, op)
        try:
            provenance(alt, norm, solver)
        except ValueError as exc:
            if str(exc) != "earlier decoder and head paths lost projection provenance":
                raise
        else:
            raise ValueError(f"source descriptor mutation survived {label}")
        rows[label] = "live matrix descriptor at head return"
    return rows


def run(elf, solver, negative):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unrecognized service image")
    previous = attention(elf, solver, False)
    layouts = {}
    for filename, name in [
        ("embedding-layout.json", "model_step"),
        ("matvec-layout.json", "matvec"),
        ("norm-call-layout.json", "norm"),
    ]:
        layouts[name] = json.loads((HERE / filename).read_text())[name]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, layouts)
        step, weights_op, norm = [
            (d / (name + ".bin")).read_bytes()
            for name in ("model_step", "matvec", "norm")
        ]
    groups = core(step, norm, solver)
    kernel = matvec(weights_op, solver)
    nc, counts = normalize(norm, 1024, NORM_RETURN)
    if {v for g in [*groups.values(), *kernel.values()] for v in g.values()} != {
        "unsat"
    } or not all(nc.values()):
        raise ValueError("invalid linked output projection, residual or norm")
    return {
        "elf_sha256": digest,
        "symbols": {n: m["sha256"] for n, m in layouts.items()},
        "attention_predecessor": previous["machine_queries"]["normal_return"],
        "matrix_groups_per_row": 256,
        "matrix_rows": 1024,
        "matrix_bytes": [OUTPUT_WEIGHTS, OUTPUT_WEIGHTS + 4194304],
        "native_matrix_cuts": sum(len(x) for x in kernel.values()),
        "native_matrix_induction": loop_geometry(solver),
        "new_machine_cuts": groups,
        "new_geometry": shape(solver),
        "post_attention_norm": nc,
        "norm_counts": counts,
        "semantic_instruction_controls": mutants(step, norm, solver)
        if negative
        else {},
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
