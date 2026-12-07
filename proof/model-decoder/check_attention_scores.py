#!/usr/bin/env python3
"""Check native attention score generation and the post-softmax value recurrence."""

import argparse
import copy
import hashlib
import json
import struct
import tempfile
from collections import Counter
from pathlib import Path

from attention_path import (
    AXPY,
    DOT,
    ENTRY,
    HEAD,
    NEXT,
    RET,
    SCORES,
    SOFTMAX,
    SQRT,
    STORE_SCORE,
    VALUE_RECORD,
    VALUES,
    Ptr,
    binary,
    plus,
    same,
    word,
)
from attention_path import Path as State
from check_decoder import HERE, IMAGES, ROOT, integration
from check_kv import run as cache_proof
from check_large_zero import solve
from check_norm_sqrt import PARAMS
from norm_reference import root
from norm_sqrt import Sqrt
from transition import bv

SCALE = 0x413504F3
SCALE_INPUT = 0x43000000
MARGIN = 0xB3B4DC
N = 128
H = 16


def mul(a, b):
    return binary("bvmul", a, b)


def shr(a, b):
    return binary("bvlshr", a, b)


def addr(r, i):
    return Ptr(r, i)


def allof(seq):
    return "(and " + " ".join(seq) + ")" if seq else "true"


def square_root(code, solver):
    # Positive, normal 128, taking the ordinary (non-carry) rounding path.
    for tail in (True, False):
        s = Sqrt(code, SQRT).run("return", (False, True, False, tail))
        assert root(SCALE_INPUT) == SCALE
        p = (
            PARAMS
            + "\n".join(s.defs)
            + f"(assert (= input {bv(SCALE_INPUT, 32)}))(assert {allof(s.guard)})(check-sat)"
        )
        sat, *val = solve(
            solver,
            "(set-logic QF_BV)" + p + f"(assert (distinct {s.s0} {bv(SCALE, 32)}))(check-sat)",
        )
        if sat == "sat":
            if val != ["unsat"]:
                raise ValueError("wrong rounded sqrt(128)")
            if s.written - set(range(19)):
                raise ValueError("invalid sqrt GPR frame")
            return len(s.visited)
    raise ValueError("linked scale never returns")


def domain():
    return (
        "(set-logic QF_BV)\n"
        + "".join(
            f"(declare-const {v} (_ BitVec 64))\n"
            for v in ("pos", "cap", "used", "layer", "h", "t", *(f"x{i}" for i in range(31)))
        )
        + f"""
(assert (and (bvult h {bv(H)}) (bvult layer {bv(28)}) (bvult pos cap) (bvule cap {bv(2048)}) (bvule t pos)
 (bvule {word(mul(plus(plus(mul("pos", 28), "layer"), 1), 2048))} used) (bvule used {word(mul("cap", 57344))})))
"""
    )


def init(code):
    s = State(code, ENTRY)
    s.x[:8] = [Ptr("meta"), "layer", "pos", Ptr("query"), 2048, Ptr("work"), 2048, Ptr("out")]
    s.cells.update(
        {
            ("meta", i, n): v
            for i, n, v in [
                (0, 8, 28),
                (8, 8, "cap"),
                (32, 8, 2048),
                (40, 8, Ptr("cache")),
                (48, 8, mul("cap", 57344)),
                (56, 8, "used"),
                (64, 1, 1),
            ]
        }
    )
    s.cells["stack", 304, 8] = 2048
    return s


def controls(code):
    p = init(code)
    p.step({HEAD}, [False] * 3)
    p0 = p.cells.copy()
    groups = {}

    def save(name, state, props):
        groups[name] = {"control": allof(state.guard), **props}

    save(
        "callee_entry",
        p,
        {
            "head_zero": same(p.x[30], 0),
            "key_group_zero": same(p.x[28], 0),
            "query_and_out_extents": allof(
                [same(p.x[21], 16), same(p.x[13], 16), same(p.cells["stack", 0, 8], 2048)]
            ),
            "cache_shape": allof(
                [
                    same(p.x[24], 28),
                    same(p.x[15], "cap"),
                    same(p.x[17], 2048),
                    same(p.x[18], "used"),
                ]
            ),
            "saved_cache_context": allof(
                [
                    same(p.cells["stack", 40, 8], Ptr("cache")),
                    same(p.cells["stack", 56, 8], 229376),
                    same(p.cells["stack", 80, 8], addr("cache", plus(mul("layer", 8192), 16))),
                    same(p.cells["stack", 112, 8], "layer"),
                    same(p.cells["stack", 72, 8], mul("cap", 57344)),
                    same(p.cells["stack", 88, 8], "used"),
                ]
            ),
            "query_pointer": same(p.cells["stack", 64, 8], Ptr("query", 16)),
            "softmax_count_slots": allof(
                [
                    same(p.cells["stack", 16, 8], binary("bvand", plus("pos", 1), 2**64 - 8)),
                    same(p.cells["stack", 24, 8], plus("pos", 1)),
                ]
            ),
            "sp_and_nonvolatile_saves": allof(
                [
                    same(p.sp, Ptr("stack")),
                    same(p.x[29], Ptr("stack", 208)),
                    *(
                        same(v, f"x{i}")
                        for i, k in [
                            (19, 296),
                            (20, 288),
                            (21, 280),
                            (22, 272),
                            (23, 264),
                            (24, 256),
                            (25, 248),
                            (26, 240),
                            (27, 232),
                            (28, 224),
                            (29, 208),
                            (30, 216),
                        ]
                        for v in [p.cells["stack", k, 8]]
                    ),
                ]
            ),
        },
    )
    fp_constants = {i: p.t.nodes[p.q[i][0]][1] for i in range(8, 16)}
    # Independently rounded source literals; scalar constants for the exponential
    # are kept live by the head transition and its real sqrt subcall.
    as_bits = lambda f: struct.unpack("<I", struct.pack("<f", f))[0]
    const = [
        -103.97208404541016,
        88.72283935546875,
        0.041666668,
        0.16666667,
        -0.000001428606765330187,
        0.008333334,
        0.0001984127,
        0.0013888889,
    ]
    groups["callee_entry"]["softmax_constants"] = allof(
        [same(fp_constants[i], as_bits(v)) for i, v in enumerate(const, 8)]
        + [
            same(p.cells["stack", 48, 4], as_bits(-0.693145751953125)),
            same(p.cells["stack", 52, 4], as_bits(1.4426950408889634)),
        ]
    )

    # Arbitrary inductive head at the loop entry.
    hq = mul("h", 512)
    grp = mul(shr("h", 1), 512)
    layer = mul("layer", 8192)
    qrow = addr("query", plus(hq, 16))
    krow = addr("cache", plus(plus(layer, grp), 16))
    outrow = addr("out", hq)
    p.x[30], p.x[28], p.cells["stack", 64, 8] = "h", mul("h", 64), qrow
    p.segment(HEAD, {SQRT}, [False])
    save(
        "head_scale_call",
        p,
        {
            "actual_link": same(p.x[30], 0xB3AF40),
            "radicand": str(p.t.nodes[p.q[0][0]] == ("bits", SCALE_INPUT)).lower(),
            "head_saved": same(p.x[25], "h"),
            "query_destination_saved": same(p.x[27], Ptr("out")),
        },
    )
    # The linked scalar sqrt model has a write-only X8..X12 scratch subset and
    # writes only S0. Havoc caller-saved registers; they are re-established.
    p.x[:19] = [f"x{i}" for i in range(19)]
    p.scalar(0, p.t.make("bits", SCALE))
    p.segment(0xB3AF40, {SCORES}, [False, False])
    common = {
        "head_plus_one": same(p.x[30], plus("h", 1)),
        "cache_live": allof(
            [
                same(p.x[1], "layer"),
                same(p.x[15], "cap"),
                same(p.x[17], 2048),
                same(p.x[18], "used"),
                same(p.x[24], 28),
            ]
        ),
        "count_and_initial_time": allof(
            [same(p.x[13], 0), same(p.x[16], plus("pos", 1)), same(p.x[2], "pos")]
        ),
        "value_lane_group": same(p.x[3], mul(shr("h", 1), 128)),
        "output_head": allof([same(p.x[11], outrow), same(p.x[12], outrow)]),
        "first_key": same(p.x[10], krow),
        "score_buffer": same(p.x[5], Ptr("work")),
        "register_frame": str(not p.stores and p.cells == {**p0, ("stack", 64, 8): qrow}).lower(),
    }
    save("head_score_setup", p, common)
    base = copy.deepcopy(p)
    # One arbitrary time t reached by induction from the zero base.
    rec = plus(mul("t", 229376), layer)
    p.x[13] = "t"
    p.x[10] = addr("cache", plus(plus(rec, grp), 16))
    p.segment(SCORES, {DOT}, [False] * 6)
    save(
        "key_record",
        p,
        {
            "actual_key_row": same(p.x[8], addr("cache", plus(plus(rec, grp), 16))),
            "query_row": same(p.x[9], qrow),
            "dot_counter": same(p.x[14], 128),
            "initial_positive_zero": str(p.t.nodes[p.q[1][0]] == ("bits", 0)).lower(),
            "no_stores": str(not p.stores).lower(),
        },
    )
    # DOT consumes X8,X9,X14 and Q1..6. Its exact 128-element recurrence is
    # certified separately. X1..7, X10..13, X15..30, S0 and all memory survive.
    for taken in (True, False):
        s = copy.deepcopy(p)
        s.scalar(1, s.t.make("dot"))
        for j in (8, 9, 14):
            s.x[j] = f"x{j}"
        s.segment(STORE_SCORE, {SCORES, SOFTMAX}, [False, taken])
        expected = s.t.make("div", s.t.make("dot"), s.t.make("bits", SCALE))
        stores = s.stores
        guard = allof(s.guard)
        boundary = "(distinct t pos)" if taken else "(= t pos)"
        save(
            "another_score" if taken else "last_score",
            s,
            {
                "control": f"(= {guard} {boundary})",
                "stored_score": allof(
                    [
                        same(stores[0][0], addr("work", mul("t", 4))),
                        str(stores[0][1:] == (4, expected) and len(stores) == 1).lower(),
                    ]
                ),
                "next_key": same(s.x[10], addr("cache", plus(plus(plus(rec, grp), 16), 229376))),
                "next_time": same(s.x[13], plus("t", 1)),
            },
        )
    # The following interval starts at the post-softmax cut. Its numeric input
    # is an arbitrary array of binary32 weights, independent of their origin.
    s = copy.deepcopy(base)
    for j in (8, 9, 10, 13, 14):
        s.x[j] = f"x{j}"
    s.x[11] = Ptr("outrow")
    s.segment(VALUES, {VALUE_RECORD}, [False])
    save(
        "value_head_init",
        s,
        {
            "positive_zero_128": str(
                s.fp == {("outrow", 4 * i): s.t.make("bits", 0) for i in range(128)}
                and list(s.writes.values()) == [1] * 128
            ).lower(),
            "first_value_base": same(s.x[10], addr("cache", plus(grp, 4096))),
            "time_zero": same(s.x[11], 0),
        },
    )
    s.x[11] = "t"
    s.segment(VALUE_RECORD, {AXPY}, [False] * 7)
    save(
        "value_record",
        s,
        {
            "time_weight": same(s.last_work, addr("work", mul("t", 4))),
            "all_value_lanes": same(s.x[8], addr("cache", plus(plus(rec, grp), 4096))),
            "next_time": same(s.x[11], plus("t", 1)),
            "head_output": same(s.x[12], outrow),
            "out_extent_reload": same(s.x[13], 16),
            "no_writes": str(not s.stores).lower(),
        },
    )
    # The compare at +0x53c sets the flags consumed after the straight-line
    # 128-lane update. FP ops and pair stores leave NZCV unchanged.
    for taken in (True, False):
        z = copy.deepcopy(s)
        z.segment(NEXT, {HEAD, RET}, [taken])
        guard = allof(z.guard)
        b = "(distinct h (_ bv15 64))" if taken else "(= h (_ bv15 64))"
        save(
            "next_head" if taken else "all_heads",
            z,
            {
                "control": f"(= {guard} {b})",
                "next_query": same(z.cells["stack", 64, 8], addr("query", plus(plus(hq, 512), 16))),
                "next_head_and_group": allof(
                    [same(z.x[30], plus("h", 1)), same(z.x[28], mul(plus("h", 1), 64))]
                ),
                "live_key_setup": allof(
                    [
                        same(z.x[13], 16),
                        same(z.x[1], "layer"),
                        same(z.x[2], "pos"),
                        same(z.x[5], Ptr("work")),
                        same(z.x[7], Ptr("out")),
                        same(z.x[0], Ptr("meta")),
                    ]
                ),
                "success_discriminant": same(z.x[8], 255),
            },
        )
    z.segment(RET, {"x30"})
    save(
        "normal_return",
        z,
        {
            "caller_sp_and_link": allof([same(z.sp, Ptr("stack", 304)), same(z.x[30], "x30")]),
            "success": same(z.x[0], 255),
            "callee_saved": allof([same(z.x[i], f"x{i}") for i in range(19, 30)]),
            "saved_d8_d15": str(
                all(
                    z.q[i][:2] == [z.t.make("initial_simd", i, j) for j in range(2)]
                    for i in range(8, 16)
                )
            ).lower(),
        },
    )
    return groups


def numeric(code, witness=False):
    s = State(code, DOT)
    s.x[9], s.x[8], s.x[14] = Ptr("qrow", 16), Ptr("krow", 16), 128
    s.scalar(1, s.t.make("bits", 0))
    s.scalar(0, s.t.make("bits", SCALE))
    before = s.x.copy()
    s.step({STORE_SCORE}, [True] * 15 + [False])
    val = s.t.make("bits", 0)
    for i in range(128):
        val = s.t.make("add", val, s.t.make("mul", s.t.make("krow", i), s.t.make("qrow", i)))
    dot_word = (s.t, s.q[1][0])
    dot = {
        "all_128_keys_and_queries": s.reads
        == Counter({(r, 4 * i): 1 for r in ("krow", "qrow") for i in range(128)}),
        "serial_separate_product_add": s.q[1][0] == val,
        "preserved_scale": s.q[0][0] == s.t.make("bits", SCALE),
        "all_16_iterations": s.visits[DOT] == 16,
        "loop_rank_branches": allof(s.guard),
        "register_frame": all(s.x[i] == before[i] for i in range(31) if i not in (8, 9, 14))
        and not s.writes,
    }
    s = State(code, AXPY)
    s.x[8], s.x[12] = Ptr("vrow"), Ptr("outrow")
    s.x[16], s.x[11] = plus("pos", 1), plus("t", 1)
    s.scalar(0, s.t.make("weight"))
    x = s.x.copy()
    s.step({MARGIN})
    expected = {
        ("outrow", 4 * i): s.t.make(
            "add", s.t.make("outrow", i), s.t.make("mul", s.t.make("vrow", i), s.t.make("weight"))
        )
        for i in range(128)
    }
    a = {
        "all_128_weighted_lanes": s.fp == expected,
        "one_store_each": s.writes == Counter({k: 1 for k in expected}),
        "all_old_and_value_reads": s.reads
        == Counter({(r, 4 * i): 1 for r in ("outrow", "vrow") for i in range(128)}),
        "scalar_integer_frame": s.x == x and not s.stores,
        "loop_guard": f"(= {s.nz[1]} (distinct t pos))",
    }
    for take, name, target in [(True, "repeat_value", VALUE_RECORD), (False, "end_value", NEXT)]:
        sr = copy.deepcopy(s)
        sr.segment(MARGIN, {VALUE_RECORD, NEXT}, [take])
        a[name] = sr.pc == target
    if witness:
        # Diagnostic values are finite and exactly representable. The
        # untrusted fixture is independent of the structural identities above.
        from norm_call_vectors import f32

        def eval_graph(t):
            out = []
            for k, *args in t.nodes:
                if k == "bits":
                    v = struct.unpack("<f", struct.pack("<I", args[0]))[0]
                elif k == "qrow":
                    v = float((args[0] * 17) % 31 - 15) / 8
                elif k == "krow":
                    v = float((args[0] * 11) % 23 - 11) / 4
                elif k == "vrow":
                    v = float((args[0] * 7) % 37 - 18) / 4
                elif k == "outrow":
                    v = float((args[0] * 5) % 29 - 14) / 8
                elif k == "weight":
                    v = 0.25
                elif k == "initial_simd":
                    v = float((args[0] + args[1]) % 9 - 4)
                elif k == "mul":
                    v = f32(out[args[0]] * out[args[1]])
                elif k == "add":
                    v = f32(out[args[0]] + out[args[1]])
                else:
                    raise ValueError(k)
                out.append(v)
            return out

        v = eval_graph(s.t)
        return [eval_graph(dot_word[0])[dot_word[1]]] + [
            v[s.fp["outrow", 4 * i]] for i in range(128)
        ]
    return dot, a


def shape(solver):
    setup = """(set-logic QF_LIA)
(declare-const cap Int)(declare-const pos Int)(declare-const t Int)(declare-const layer Int)
(declare-const used Int)(declare-const h Int)(declare-const i Int)(declare-const witness Int)
(define-fun n () Int (+ pos 1))(define-fun n8 () Int (* 8 (div n 8)))
(define-fun base () Int (* 2048 (+ (* t 28) layer)))
(define-fun k () Int (+ base (* 128 (div h 2))))
(define-fun seen ((a Int)) Bool (< witness a))
(assert (and (<= 1 cap) (<= cap 2048) (<= 0 pos) (< pos cap) (<= 0 t) (<= t pos)
 (<= 0 layer) (< layer 28) (<= 0 h) (< h 16) (<= 0 i) (< i 128)
 (<= (* 2048 (+ (* pos 28) layer 1)) used) (<= used (* cap 57344))))
"""
    goals = {
        "all_key_value_words_published": "(and (<= base (+ k i)) (< (+ k i 1024) (+ base 2048)) (<= (+ base 2048) used))",
        "positive_positions": "(and (<= 1 n) (<= n 2048) (<= 0 t) (< t n))",
        "query_output_rows": "(and (<= 0 (+ (* h 128) i)) (< (+ (* h 128) i) 2048) (= (div (+ (* h 128) i) 128) h))",
        "adjacent_heads_share_kv": "(= (div (* 64 h) 128) (div h 2))",
        "source_stride": "(= (+ (* k 4) 229376) (* 4 (+ (* 2048 (+ (* (+ t 1) 28) layer)) (* 128 (div h 2)))))",
        "position_visit_rank": "(and (= (seen (+ t 1)) (or (seen t) (= witness t))) (=> (<= 0 witness) (not (seen 0))) (=> (and (<= 0 witness) (< witness n)) (seen n)) (= (= t pos) (= (- n t) 1)))",
        "head_visit_rank": "(and (= (seen (+ h 1)) (or (seen h) (= witness h))) (= (= h 15) (= (- 16 h) 1)) (=> (and (<= 0 witness) (< witness 16)) (seen 16)))",
        "weighted_update_in_chronological_order": "(and (= (- n (+ t 1)) (- (- n t) 1)) (>= (- n (+ t 1)) 0) (< (- n (+ t 1)) (- n t)))",
        "scale_once_each_head": "(and (> (- 16 h) 0) (= (- 16 (+ h 1)) (- (- 16 h) 1)))",
        "softmax_division_partition": "(and (<= 0 n8) (<= n8 n) (< (- n n8) 8) (= (mod n8 8) 0) (= (< n 8) (= n8 0)))",
        "vector_division_rank": "(=> (< (* t 8) n8) (and (<= (+ (* t 8) 8) n8) (= (= (- n8 (* t 8)) 8) (= (+ (* t 8) 8) n8))))",
        "scalar_tail_visits": "(=> (and (<= n8 t) (< t n)) (and (>= (- n (+ t 1)) 0) (<= (+ t 1) n)))",
        "maximum_and_exponential_visit": "(and (= (+ (* 4 t) 4) (* 4 (+ t 1))) (<= (* 4 (+ t 1)) (* 4 n)))",
        "all_accesses_fit_machine": "(and (< (* 4 used) 18446744073709551616) (< (+ (* 4 k) 4096 512) 18446744073709551616) (< (+ (* t 28) layer) 18446744073709551616))",
    }
    ans = solve(
        solver,
        setup
        + "(check-sat)"
        + "".join(f"(push)(assert (not {p}))(check-sat)(pop)" for p in goals.values()),
    )
    if ans != ["sat"] + ["unsat"] * len(goals):
        raise ValueError("natural attention loop rank or layout")
    # Binary multiple-of-eight mask used by the vector/scalar split.
    q = (
        domain()
        + f"(assert (distinct (bvand {word(plus('pos', 1))} {bv(2**64 - 8)}) {word(mul(shr(plus('pos', 1), 3), 8))}))(check-sat)"
    )
    if solve(solver, q) != ["unsat"]:
        raise ValueError("vector count mask")
    geometry = """
    (declare-const cache Int)(declare-const stack Int)(declare-const q Int)(declare-const work Int)(declare-const out Int)(declare-const meta Int)
    (define-fun ext ((a Int)(sz Int)) Bool (and (<= 0 a) (< (+ a sz) 18446744073709551616)))
    (define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
    (define-fun clen () Int (* cap 229376))
    (assert (and (ext cache clen) (ext stack 312) (ext meta 65) (ext q 8192) (ext work 8192) (ext out 8192) (= (mod stack 16) 0)))
    """
    regions = [
        ("cache", "clen"),
        ("stack", "312"),
        ("q", "8192"),
        ("work", "8192"),
        ("out", "8192"),
        ("meta", "65"),
    ]
    geometry += (
        "(assert "
        + allof(
            [
                f"(sep {a} {n} {b} {m})"
                for j, (a, n) in enumerate(regions)
                for b, m in regions[j + 1 :]
            ]
        )
        + ")"
    )
    ranges = {
        "key_and_value_ranges": "(and (<= cache (+ cache (* 4 k))) (<= (+ cache (* 4 k) 4096 512) (+ cache clen)))",
        "head_disjoint_from_other_outputs": "(=> (and (<= 0 witness) (< witness 16) (distinct witness h)) (sep (+ out (* h 512)) 512 (+ out (* witness 512)) 512))",
        "each_score_in_place": "(and (<= work (+ work (* t 4))) (<= (+ work (* t 4) 4) (+ work 8192)) (sep (+ work (* t 4)) 4 cache clen) (sep (+ work (* t 4)) 4 stack 312))",
        "weighted_output_stores": "(and (sep (+ out (* h 512)) 512 work 8192) (sep (+ out (* h 512)) 512 q 8192) (sep (+ out (* h 512)) 512 cache clen) (sep (+ out (* h 512)) 512 meta 65))",
        "ninth_argument_above_local_frame": "(sep stack 304 (+ stack 304) 8)",
    }
    out = solve(
        solver,
        setup
        + geometry
        + "(check-sat)"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)" for g in ranges.values()),
    )
    if out != ["sat"] + ["unsat"] * len(ranges):
        raise ValueError("attention alias or range failure")
    return list(goals) + ["machine_vector_mask"] + list(ranges)


def discharge(groups, solver, selection=None):
    out = {}
    for name, props in groups.items():
        if selection:
            if name != selection[0]:
                continue
            props = {selection[1]: props[selection[1]]}
        pre, *answers = solve(
            solver,
            domain()
            + "(check-sat)"
            + "".join(f"(push)(assert (not {x}))(check-sat)(pop)" for x in props.values()),
        )
        if pre != "sat" or len(answers) != len(props):
            raise ValueError("infeasible native cut " + name)
        out[name] = dict(zip(props, answers))
    return out


def mutations(code, solver):
    from softmax_frame import frame_cuts

    def patch(pc, op):
        b = bytearray(code)
        struct.pack_into("<I", b, pc - ENTRY, op)
        return b

    out = {}
    original = numeric(code, True)
    for name, pc, op, grp, prop in [
        ("halve_record_stride", 0xB3AEA0, 0xD37FF929, "callee_entry", "saved_cache_context"),
        ("wrong_head_key_group", 0xB3AF40, 0xD379E328, "head_score_setup", "value_lane_group"),
        ("repeat_previous_key", 0xB3B06C, 0x8B1F014A, "another_score", "next_key"),
        ("write_score_from_scale", 0xB3B070, 0xBC2D78A0, "another_score", "stored_score"),
        ("use_k_instead_of_v", 0xB3B29C, 0xAA0303EB, "value_head_init", "first_value_base"),
        ("return_old_query", 0xB3B4EC, 0x91040108, "next_head", "next_query"),
    ]:
        cases = controls(patch(pc, op))
        if discharge(cases, solver, (grp, prop)) != {grp: {prop: "sat"}}:
            raise ValueError("missing counterexample " + name)
        out[name] = grp + "." + prop
    for name, pc, op, group, prop in [
        ("cross_dot_halves", 0xB3B010, 0x6E22DC82, 0, "serial_separate_product_add"),
        ("repeat_dot_lane", 0xB3B014, 0x5E140443, 0, "serial_separate_product_add"),
        ("last_add_duplicates_lane", 0xB3B04C, 0x1E242821, 0, "serial_separate_product_add"),
        ("weighted_values_use_old_accumulator", 0xB3B32C, 0x4F809081, 1, "all_128_weighted_lanes"),
        ("last_value_uses_wrong_lane", 0xB3B4D0, 0x4E21D460, 1, "all_128_weighted_lanes"),
    ]:
        z = numeric(patch(pc, op))
        if z[group][prop] is not False:
            raise ValueError("unexpected numeric mutation " + name)
        changed = numeric(patch(pc, op), True)
        i = next((i for i, (a, b) in enumerate(zip(original, changed)) if a != b), None)
        if i is None:
            raise ValueError("no finite numerical counterexample " + name)
        out[name] = {
            "claim": prop,
            "target": "dot" if i == 0 else f"value_{i - 1}",
            "correct": original[i],
            "mutant": changed[i],
        }
    for name, pc, op, prop in [
        ("max_skips_scores", 0xB3B08C, 0xBC408500, "maximum_repeat"),
        ("exp_store_overlaps", 0xB3B0C4, 0xBC000503, "exp_repeat"),
        ("divide_seven_at_a_time", 0xB3B208, 0xF1001D29, "divide_eight_repeat"),
    ]:
        goal = frame_cuts(patch(pc, op))[prop]
        if solve(solver, domain() + f"(assert (not {goal}))(check-sat)") != ["sat"]:
            raise ValueError("undetected softmax frame mutation " + name)
        out[name] = prop
    return out


def run(elf, solver, negative):
    from softmax_frame import exp_paths, frame_cuts

    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service executable")
    previous = cache_proof(elf, solver, False)
    layout = {}
    for filename in ("attention-layout.json", "norm-sqrt-layout.json"):
        layout.update(json.loads((HERE / filename).read_text()))
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, layout)
        code = (d / "attention.bin").read_bytes()
        sqrt = (d / "sqrtf.bin").read_bytes()
    groups = controls(code)
    for name, part in zip(("dot128", "weighted128"), numeric(code), strict=True):
        groups[name] = {k: (str(v).lower() if isinstance(v, bool) else v) for k, v in part.items()}
    groups["softmax_frame"] = frame_cuts(code)
    checks = discharge(groups, solver)
    if {v for g in checks.values() for v in g.values()} != {"unsat"}:
        raise ValueError(f"attention counterexample {checks}")
    return {
        "elf_sha256": digest,
        "attention_sha256": layout["attention"]["sha256"],
        "scale_bits": hex(SCALE),
        "sqrt_instructions": square_root(sqrt, solver),
        "prerequisite_cache_call": previous["cut_obligations"]["attention"],
        "machine_queries": checks,
        "termination_and_indices": shape(solver),
        "exp_frame": exp_paths(code),
        "controls": mutations(code, solver) if negative else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.solver, args.controls), indent=2))
