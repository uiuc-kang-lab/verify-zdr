#!/usr/bin/env python3
"""Check the 128-wide RMS and all 24 linked layer-zero norm/rotate heads."""

import argparse
import copy
import hashlib
import json
import re
import struct
import tempfile
from collections import Counter
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from check_matvec import run as projections
from check_norm_body import concrete_witness, full_trace_queries, prove, spec
from head_path import (
    END,
    HEAD,
    K_WEIGHT,
    LINKS,
    Q_WEIGHT,
    QUERY,
    ROPE,
    STEP,
    VALUE,
    Address,
    Heads,
    Terms,
    position_facts,
    prefix,
    substitute,
)
from norm_body import NORM


def source_table():
    content = (ROOT / "src/rope_data.rs").read_text()
    start = "pub const ROPE_BITS: [u32; 262_144] = ["
    contents = content.split(start)[1].split("];")[0]
    data = re.sub(r"//[^\n]*", "", contents)
    values = [x.strip() for x in data.strip().removesuffix(",").split(",")]
    if len(values) != 262144 or not all(re.fullmatch("0x[0-9a-fA-F]{8}", w) for w in values):
        raise ValueError("invalid literal table")
    return struct.pack("<262144I", *(int(w, 16) for w in values))


def check_frame(solver):
    # Named regions in the machine model are nonwrapping intervals. Stack and
    # decoder are disjoint from the read-only packed model and image constants.
    pre = """(set-logic QF_LIA)
(declare-const h Int)(declare-const i Int)(declare-const p Int)
(assert (and (<= 0 h) (< h 24) (<= 0 i) (< i 128) (<= 0 p) (< p 2048)))
(define-fun base () Int (+ 8296 (* h 512)))
(define-fun target () Int (+ base (* i 4)))
(define-fun lane () Int (mod i 64))
(define-fun stride () Int (* (+ (* p 64) lane) 8))
"""
    props = {
        "head_in_query_or_key": "(ite (< h 16) (and (<= 8296 target) (<= (+ target 4) 16488)) (and (<= 16488 target) (<= (+ target 4) 20584)))",
        "distinct_rows": "(and (= (div (- target 8296) 512) h) (= (mod (div (- target 8296) 4) 128) i))",
        "disjoint_scratch_descriptor_spills": "(and (<= 0 248) (<= (+ 248 24) 272) (<= (+ 272 512) 8576) (<= 0 (* 4 i)) (<= (+ 272 (* 4 i) 4) 784))",
        "sine_and_cosine_in_table": "(and (<= 0 stride) (<= (+ stride 8) 1048576))",
        "norm_weights_within_layer": f"(and (<= 311164928 {Q_WEIGHT}) (<= (+ {Q_WEIGHT} 256) {K_WEIGHT}) (<= (+ {K_WEIGHT} 256) 342626816))",
    }
    if solve(
        solver,
        pre
        + "(check-sat)"
        + "".join(f"(push)(assert (not {p}))(check-sat)(pop)" for p in props.values()),
    ) != ["sat"] + ["unsat"] * len(props):
        raise ValueError("head geometry")
    return list(props)


def fp_checks(solver):
    decl = (HERE / "norm_fp.smt2").read_text()
    # FSUB may treat the second NaN sign specially in the architecture. Its
    # canonical value depends only on whether NaN was produced in that case.
    goals = {
        "width_128": "(= (encode ((_ to_fp 8 24) RNE #x00000080)) #x43000000)",
        "subtract_nan": "(=> (or (nan a) (nan b)) (fp.isNaN (fp.sub RNE (value a) (value b))))",
        "canonical_subtract_numeric": "(=> (not (or (nan a) (nan b))) (= (encode (fp.sub RNE (value a) (value b))) (encode (fp.sub RNE (value (canonical a)) (value (canonical b))))))",
    }
    for name, goal in goals.items():
        if solve(solver, decl + f"\n(assert (not {goal}))(check-sat)") != ["unsat"]:
            raise ValueError(f"false FP law {name}")
    # #99 identifies canonical ARM add with encode(fp.add RNE ...).
    # SMT floating-point equality here distinguishes signed zeros and includes
    # the unique abstract FP NaN. Congruence under encode preserves equality.
    import cvc5
    from cvc5 import Kind

    c = cvc5.Solver()
    c.setLogic("QF_FP")
    sort = c.mkFloatingPointSort(8, 24)
    a, b = (c.mkConst(sort, name) for name in ("a", "b"))
    rnd = c.mkRoundingMode(cvc5.RoundingMode.ROUND_NEAREST_TIES_TO_EVEN)
    ab = c.mkTerm(Kind.FLOATINGPOINT_ADD, rnd, a, b)
    ba = c.mkTerm(Kind.FLOATINGPOINT_ADD, rnd, b, a)
    c.assertFormula(c.mkTerm(Kind.DISTINCT, ab, ba))
    if not c.checkSat().isUnsat():
        raise ValueError("binary32 addition order")
    return list(goals) + ["canonical_add_commutes"]


def values(state, table):
    """A finite witness for changed FP instructions using actual position 17."""
    import math

    from norm_call_vectors import f32

    coeff = struct.unpack_from("<128f", table, 17 * 512)
    out = []
    for tag, *args in state.t.nodes:
        a = args[0]
        if tag == "projection":
            value = float((a // 4) % 91 - 45) / 16
        elif tag == "model_byte":
            value = (0x80, 0x3F)[a % 2]
        elif tag == "bits":
            value = struct.unpack("<f", struct.pack("<I", a))[0]
        elif tag == "lsl":
            value = out[a] << args[1]
        elif tag == "or":
            value = struct.unpack("<f", struct.pack("<I", out[a] | out[args[1]]))[0]
        elif tag == "table_word":
            value = coeff[a]
        elif tag == "sqrt_bits":
            value = f32(math.sqrt(out[a]))
        else:
            x, y = out[a], out[args[1]]
            if tag == "add":
                value = f32(x + y)
            elif tag == "sub":
                value = f32(x - y)
            elif tag == "mul":
                value = f32(x * y)
            elif tag == "div":
                value = f32(x / y)
            else:
                raise ValueError(tag)
        out.append(value)
    return [
        struct.pack("<f", out[state.words[Address("obj", a)]]).hex() for a in range(QUERY, VALUE, 4)
    ]


def result(state):
    """Independently specify normalization and split-half rotary by source index."""
    t = state.t
    template = Terms()
    _, _, out = spec(template, HEAD)
    expected = {}
    for h in range(24):
        start = QUERY + 512 * h
        xs = [t.make("projection", start + 4 * i) for i in range(HEAD)]
        ys = substitute(
            template,
            [out[i] for i in range(HEAD)],
            t,
            xs,
            Q_WEIGHT if h < 16 else K_WEIGHT,
        )
        for i in range(64):
            sine, cosine = (t.make("table_word", 2 * i + j) for j in range(2))
            left, right = ys[i], ys[i + 64]
            expected[start + 4 * i] = t.make(
                "sub", t.make("mul", left, cosine), t.make("mul", right, sine)
            )
            expected[start + 4 * i + 256] = t.make(
                "add", t.make("mul", right, cosine), t.make("mul", left, sine)
            )
    return {
        "all_24_normal_returns": state.calls == [a - 4 for a in LINKS] and state.pc == END,
        "all_3072_rotated_words": all(
            state.words[Address("obj", a)] == v for a, v in expected.items()
        ),
        "each_output_written_once": state.writes == Counter({a: 1 for a in expected}),
        "all_128_coefficients_once_per_head": state.loads
        == Counter({4 * i: 24 for i in range(128)}),
        "all_1024_value_words_preserved": all(
            state.words[Address("obj", VALUE + 4 * i)] == t.make("projection", VALUE + 4 * i)
            for i in range(1024)
        ),
    }


def mutate(code, pc, op, start):
    altered = bytearray(code)
    struct.pack_into("<I", altered, pc - start, op)
    return altered


def controls(scalar, step, norm, table, solver):
    wrong = {}
    real = values(Heads(copy.deepcopy(scalar), step, norm).run(), table)
    for name, pc, op in [
        ("simd_upper_sine_instead_of_cos", 0xB3E55C, 0x6E23DC03),
        ("simd_subtract_adds", 0xB3E564, 0x4E25D481),
        ("scalar_repeats_upper", 0xB3E5CC, 0x1E2538A2),
        ("last_key_reverses_difference", 0xB3EF30, 0x1E2438A2),
    ]:
        s = Heads(copy.deepcopy(scalar), mutate(step, pc, op, STEP), norm).run()
        checks = result(s)
        if checks["all_3072_rotated_words"] or not all(
            v for k, v in checks.items() if k != "all_3072_rotated_words"
        ):
            raise ValueError("wrong arithmetic or footprint witness " + name)
        altered = values(s, table)
        lane = next((i for i, (a, b) in enumerate(zip(real, altered)) if a != b), None)
        if lane is None:
            raise ValueError("no numerical witness " + name)
        wrong[name] = {
            "lane": lane,
            "expected_le": real[lane],
            "mutated_le": altered[lane],
        }
    for name, pc, op, msg in [
        ("reuse_query_norm_for_key", 0xB3E5F8, 0x52810008, "head 16 norm weights"),
        ("halve_query_weight_slice", 0xB3E4C0, 0x52801008, "head 0 norm weights"),
        ("query_norm_uses_64_inputs", 0xB3E4D8, 0x52800801, "head 0 norm ABI"),
        ("exit_query_loop_one_head_early", 0xB3E5E4, 0xF11C035F, "head 15 norm ABI"),
        ("overlap_key_heads", 0xB3E6B8, 0x52880D18, "head 17 norm ABI"),
    ]:
        try:
            Heads(copy.deepcopy(scalar), mutate(step, pc, op, STEP), norm).run()
        except ValueError as e:
            if str(e) != msg:
                raise
        else:
            raise ValueError("wrong caller mutation survived " + name)
        wrong[name] = msg
    for name, pc, op, claim in [
        ("head_norm_wrong_square", 0xB3A718, 0x6E22DC21, "positive_zero_serial_fold"),
        ("head_norm_wrong_weight", 0xB3A870, 0x3940010C, "all_bf16_output_words"),
    ]:
        checks, _ = prove(mutate(norm, pc, op, NORM), HEAD, LINKS[0])
        witness = 0 if claim == "positive_zero_serial_fold" else "rounding"
        if checks[claim] or not concrete_witness(mutate(norm, pc, op, NORM), claim, witness, HEAD):
            raise ValueError("width-128 norm mutation survived " + name)
        wrong[name] = claim
    stride = mutate(step, 0xB3DE20, 0x8B1021B0, STEP)  # base + pos<<8 instead of pos<<9
    _, _, facts = position_facts(stride, solver)
    if {k for k, v in facts.items() if v == "sat"} != {"row_address", "cosine_address"} or not set(
        facts.values()
    ) <= {"sat", "unsat"}:
        raise ValueError("wrong position stride did not fail at both table addresses")
    wrong["half_position_stride"] = ["row_address", "cosine_address"]
    return wrong


def run(elf, solver, negative):
    source = elf.read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unqualified service ELF")
    linked_table = integration.native.elf._linked_data(source, ROPE, 2048 * 512, 4)
    if linked_table != source_table():
        raise ValueError("compiled read-only rotary table differs from source initializer")
    parent = projections(elf, solver, False)
    layout = {}
    for file, name in [
        ("embedding-layout.json", "model_step"),
        ("norm-call-layout.json", "norm"),
    ]:
        layout[name] = json.loads((HERE / file).read_text())[name]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, layout)
        step, norm = ((d / (name + ".bin")).read_bytes() for name in ("model_step", "norm"))
    s, count = prefix(step, solver)
    h = Heads(copy.deepcopy(s), step, norm).run()
    checks = result(h)
    norm_checks, counts = prove(norm, HEAD, LINKS[0])
    # Every native call restores its own literal LR, even for the unrolled keys.
    if (
        not all(checks.values())
        or not all(norm_checks.values())
        or not all(prove(norm, HEAD, lr)[0]["original_return"] for lr in sorted(set(LINKS)))
    ):
        raise ValueError(f"native head postcondition failed {checks} {norm_checks}")
    return {
        "elf_sha256": digest,
        "linked_sha256": {k: v["sha256"] for k, v in layout.items()},
        "rotary_table_sha256": hashlib.sha256(linked_table).hexdigest(),
        "rotary_table_words": len(linked_table) // 4,
        "position_prefix_queries": count,
        "geometry": check_frame(solver),
        "prerequisite_projection_calls": list(parent["caller"]),
        "fp32_new_queries": fp_checks(solver),
        "prerequisite_fp32_laws": parent["fp32_laws"],
        "width_128": norm_checks,
        "norm_trace": counts,
        "width_128_trace_queries": full_trace_queries(norm, solver, HEAD, LINKS[0]),
        "postcondition": checks,
        "caller_instructions": h.instructions,
        "norm_callsites": [hex(x - 4) for x in sorted(set(LINKS))],
        "controls": controls(s, step, norm, linked_table, solver) if negative else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
