#!/usr/bin/env python3
"""Check the native FFN suffix for each layer and compose layer zero from decoder entry."""

import argparse
import hashlib
import json
import os
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from check_norm_call import LAYER_SIZE
from check_output_projection import run as previous
from check_softmax import run as softmax
from ffn_caller import (
    DECL,
    LAYER_DONE,
    MATRICES,
    SECOND_RESIDUAL,
    caller,
    solve_caller,
    zero_entry,
)
from norm_call_path import STEP
from output_projection import MAT_DECL, discharge, residual
from silu_control import loops
from silu_lane import BASE, check, values


def geometry(solver):
    d = """(set-logic QF_LIA)
(declare-const l Int)(declare-const row Int)(declare-const i Int)
(declare-const obj Int)(declare-const model Int)(declare-const sp Int)(declare-const k Int)(declare-const cap Int)
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
(define-fun ok ((a Int)(n Int)) Bool (and (<= 0 a) (< (+ a n) 18446744073709551616)))
(assert (and (<= 0 l) (< l 28) (<= 0 row) (<= 0 i) (<= 1 cap) (<= cap 2048)
 (ok obj 69736) (ok model 1192099840) (ok (- sp 304) 8880) (= (mod sp 16) 0) (ok k (* 229376 cap))
 (sep obj 69736 model 1192099840) (sep obj 69736 (- sp 304) 8880)
 (sep model 1192099840 (- sp 304) 8880) (sep k (* cap 229376) obj 69736)
 (sep k (* cap 229376) (- sp 304) 8880) (sep k (* cap 229376) model 1192099840)))
(define-fun base () Int (+ model 311164928 (* l 31461888)))
"""
    goals = {}
    for name, start, cols, rows, src, dst, _ in MATRICES:
        w = f"(+ base {start * 2})"
        n = rows * cols * 2
        a = f"(+ obj {src})"
        b = f"(+ obj {dst})"
        goals[name + "_all_weights"] = (
            f"(=> (and (< row {rows}) (< i {cols})) (and (<= {w} (+ {w} (* row {2 * cols}) (* i 2))) (<= (+ {w} (* row {2 * cols}) (* i 2) 2) (+ {w} {n})) (<= (+ {w} {n}) (+ base {LAYER_SIZE})) (<= (+ base {LAYER_SIZE}) (+ model 1192099840))))"
        )
        goals[name + "_operands"] = (
            f"(and (= {cols} (* 8 {cols // 8})) (ok {a} {cols * 4}) (ok {b} {rows * 4}) (ok {w} {n}) (sep {a} {cols * 4} {b} {rows * 4}) (sep {b} {rows * 4} {w} {n}) (sep {b} {rows * 4} (- sp 16) 16) (sep {a} {cols * 4} (- sp 16) 16) (sep (- sp 16) 16 {w} {n}) (sep (+ sp 272) 24 {b} {rows * 4}) (sep (+ sp 272) 24 (- sp 16) 16))"
        )
    writes = [
        ("(- sp 304)", "304"),
        ("(+ sp 272)", "8192"),
        ("sp", "8"),
        ("k", "(* 229376 cap)"),
        ("(+ obj 24)", "80"),
        ("(+ obj 104)", "69632"),
    ]
    for offset, n in ((104, 8), (140, 4), (144, 8), (152, 8)):
        goals[f"saved_{offset}"] = (
            "(and "
            + " ".join(f"(sep (+ sp {offset}) {n} {a} {sz})" for a, sz in writes)
            + ")"
        )
    goals["gate_up_and_original_hidden"] = (
        "(and (sep (+ obj 36968) 12288 (+ obj 49256) 12288) (sep (+ obj 104) 4096 (+ obj 36968) 12288) (sep (+ obj 104) 4096 (+ obj 49256) 12288) (sep (+ obj 104) 4096 (+ obj 32872) 4096))"
    )
    goals["last_layer_and_retained_final_norm"] = (
        f"(=> (= l 27) (= (+ base {LAYER_SIZE} 2048) (+ model 1192099840)))"
    )
    res = discharge(d, [], goals, solver)
    check(set(res.values()) == {"unsat"}, "bad FFN geometry")
    return res


def patch(data, base, pc, new):
    c = bytearray(data)
    check(
        struct.unpack_from("<I", c, pc - base)[0] != new,
        "unchanged instruction control",
    )
    struct.pack_into("<I", c, pc - base, new)
    return c


def controls(step, act, solver):
    out = {}
    for name, pc, w, g, claim in [
        ("gate_wrong_width", 0xB3F1C4, 0x52810002, "gate", "args"),
        ("gate_weight_offset", 0xB3F1A8, 0x52824028, "gate", "packed_source"),
        ("up_uses_gate_matrix", 0xB3F1E0, 0x8B1C0288, "up", "packed_source"),
        ("short_up_rows", 0xB3F1F0, 0x52808004, "up", "args"),
        ("wrong_activation_operand", 0xB3F204, 0x8B1C0262, "silu_call", "args"),
        ("down_uses_norm", 0xB3F220, 0x8B160261, "down", "args"),
        ("wrong_down_weight_size", 0xB3F230, 0xA9116BE8, "down", "packed_source"),
        ("exit_one_layer_early", 0xB3F284, 0xF1006E3F, "last_layer", "exact_branch"),
    ]:
        changed = patch(step, STEP, pc, w)
        res = discharge(DECL, [], {claim: caller(changed)[g][claim]}, solver)
        check(res[claim] == "sat", "survived caller mutation " + name)
        out[name] = claim
    os = patch(step, STEP, 0xB3F25C, 0x4E23D401)
    z, terms = residual(os, SECOND_RESIDUAL, LAYER_DONE)
    claim = "all_eight_addends_and_stores"
    check(
        discharge(MAT_DECL, z.defs, {claim: terms[claim]}, solver)[claim] == "sat",
        "second residual mutation survived",
    )
    out["duplicate_residual_addend"] = claim
    for name, pc, w, scope, reason in [
        ("wrong_simd_scale", 0xB3AAF4, 0x6E22DD0A, values, "wrong SIMD scale exponent"),
        (
            "wrong_simd_coefficient",
            0xB3AB68,
            0x4E35D58C,
            values,
            "simd SiLU value differs",
        ),
        (
            "wrong_simd_denominator",
            0xB3ABD8,
            0x6E26FD04,
            values,
            "simd SiLU value differs",
        ),
        (
            "wrong_simd_nan_blend",
            0xB3ABD4,
            0x6EED1F64,
            values,
            "simd SiLU value differs",
        ),
        (
            "wrong_scalar_coefficient",
            0xB3AD34,
            0x1E352B5A,
            values,
            "scalar SiLU value differs",
        ),
        (
            "wrong_scalar_saturation",
            0xB3ACB8,
            0x540006AD,
            values,
            "wrong scalar SiLU classification",
        ),
        (
            "wrong_saved_lr",
            0xB3ADB4,
            0xA9447FFD,
            lambda c: loops(c, solver),
            "SiLU nonvolatile frame not restored",
        ),
        (
            "vector_advance_by_two",
            0xB3AAEC,
            0xF100096B,
            lambda c: loops(c, solver),
            "wrong SiLU vector count",
        ),
        (
            "scalar_skip_last",
            0xB3ADAC,
            0xEB08007F,
            lambda c: loops(c, solver),
            "wrong scalar cleanup memory",
        ),
    ]:
        try:
            scope(patch(act, BASE, pc, w))
        except ValueError as e:
            if reason not in str(e):
                raise
        else:
            raise ValueError("survived SiLU mutation: " + name)
        out[name] = reason
    return out


def run(elf, solver, verus, negative):
    for name, digest in {
        "transformer.rs": "71bfb151b8cbde3c19460eebf27058928aeec480b23d891f7abb911bc7ef5a22",
        "decoder_model.rs": "49b5de63157d5de8675b2b8f1c4e76458d7c6c01d3773d52778f0df6b0a708ff",
        "decoder.rs": "7ec47a5e014790b473c972e62366d4076cc47b0e1c62a07a7314ae9ec801432c",
    }.items():
        check(
            hashlib.sha256((ROOT / "src" / name).read_bytes()).hexdigest() == digest,
            "changed source layer equations",
        )
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    check(digest in IMAGES, "unknown service ELF")
    prefix = previous(elf, solver, False)
    prob = softmax(elf, solver, verus, False)
    check(
        prefix["elf_sha256"] == prob["elf_sha256"] == digest
        and prob["whole_bounded_attention_return"]
        and all(prefix["post_attention_norm"].values()),
        "broken attention-to-FFN composition",
    )
    layout = {}
    for fn, n in [
        ("ffn", "silu_mul"),
        ("embedding", "model_step"),
        ("norm-call", "norm"),
        ("matvec", "matvec"),
    ]:
        layout[n] = json.loads((HERE / (fn + "-layout.json")).read_text())[n]
    with tempfile.TemporaryDirectory() as tmp:
        q = Path(tmp)
        integration.bind_code(elf, q, digest, layout)
        step, act, norm = [
            (q / (n + ".bin")).read_bytes() for n in ("model_step", "silu_mul", "norm")
        ]
    check(
        prefix["symbols"]["matvec"] == layout["matvec"]["sha256"],
        "different matrix kernel",
    )
    entry_live = zero_entry(step, norm, solver)
    calls = solve_caller(step, solver)
    z, g = residual(step, SECOND_RESIDUAL, LAYER_DONE)
    calls["second_residual"] = discharge(MAT_DECL, z.defs, g, solver)
    check(
        all(v == "unsat" for gs in calls.values() for v in gs.values()),
        "FFN call or residual mismatch",
    )
    guards = solve(solver, (HERE / "silu_guard.smt2").read_text())
    check(
        guards == ["sat", "unsat", "sat", "unsat"],
        "SiLU classification did not match source",
    )
    return {
        "elf_sha256": digest,
        "symbols": {k: v["sha256"] for k, v in layout.items()},
        "start": "0xb3f184",
        "backedge": "0xb3ded4",
        "last_layer_exit": "0xb3f28c",
        "decoder_entry_established_layer": 0,
        "suffix_conditional_layers": [0, 27],
        "projection_width_and_rows": {
            name: [cols, rows] for name, _, cols, rows, *_ in MATRICES
        },
        "layer_zero_live_entry": entry_live,
        "caller_and_residual": calls,
        "geometry": geometry(solver),
        "activation_returns": loops(act, solver),
        "activation_value_cases": values(act),
        "binary32_classification": guards,
        "source_attention_return": prob["whole_bounded_attention_return"],
        "inherited_exponential_laws": prob["fp_laws"],
        "inherited_scale_relations": prob["integer_laws"],
        "source_fold_proofs": prob["source_folds_verus"],
        "semantic_controls": controls(step, act, solver) if negative else {},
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
