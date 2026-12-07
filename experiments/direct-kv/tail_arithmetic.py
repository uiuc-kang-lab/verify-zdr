"""Check candidate residual memory, logit classes, loop counts and weight extents."""

from collections import Counter

from check_large_zero import solve
from check_matvec import DECL as MAT_DECL, both, eq, footprints
from logit_return import ADVANCE, GROUP, INF, NAN, STEP, group
from matvec_machine import add, pack, word_at, write_word
from output_projection import Residual, discharge
from transition import bv


def residual(blob, start, stop, solver, selection=None):
    # The residual decoder indexes words by historical STEP; its only control
    # target is a PC-relative backedge, checked against the actual loop start.
    s = Residual(blob, STEP + start).run_group(STEP + stop)
    dest = add("x8", 104)
    source = "x20"

    def lane(j):
        return f"(fa {word_at('mem', add(dest, 4 * j), 4)} {word_at('mem', add(source, 4 * j), 4)})"

    expected = "mem"
    for j in (0, 4):
        expected = write_word(
            expected, add(dest, 4 * j), 16, pack([lane(i) for i in range(j, j + 4)])
        )
    goals = {
        "eight_rounded_words_and_all_other_bytes": eq(s.mem, expected),
        "loads": footprints(
            s.reads,
            [(source, 16), (add(source, 16), 16), (dest, 16), (add(dest, 16), 16)],
        ),
        "stores": footprints(s.stores, [(dest, 16), (add(dest, 16), 16)]),
        "both_cursors": both(eq(s.x[8], add("x8", 32)), eq(s.x[20], add(source, 32))),
        "loop_rank_and_exit": both(
            eq(s.x[10], f"(bvsub x10 {bv(8)})"), eq(s.zero, eq("x10", bv(8)))
        ),
        "all_frame_and_live": str(s.sp == "sp" and s.written == {8, 10, 20}).lower(),
    }
    if selection:
        goals = {selection: goals[selection]}
    return discharge(MAT_DECL, s.defs, goals, solver)


def canonical(blob):
    # The historical eight-lane decoder uses a fixed PC coordinate system.
    # Rebasing the bytes by one constant preserves every supported relative
    # control target. The inner checker accepts no absolute addressing or
    # calls. All 61 candidate instruction sites must be reached.
    start, stop = 0x170C, 0x1800
    if start - 0x1700 != GROUP - ADVANCE:
        raise ValueError("wrong countdown offset")
    relocated = bytes(GROUP - STEP) + blob[start:stop]
    seen = Counter()
    for mask in range(256):
        seen.update(group(relocated, mask, INF, NAN))
    if set(seen) != set(range(GROUP, GROUP + (stop - start), 4)):
        raise ValueError("unvisited candidate logit instruction")
    return {
        "candidate_group_words": len(seen),
        "class_masks": 256,
        "groups": 18992,
        "public_words": 151936,
    }


def geometry(solver):
    prefix = """(set-logic QF_LIA)
(declare-const o Int)(declare-const s Int)(declare-const m Int)(declare-const logits Int)
(declare-const l Int)(declare-const i Int)(declare-const j Int)(declare-const g Int)(declare-const c Int)(declare-const row Int)(declare-const chan Int)
(define-fun sep ((a Int)(n Int)(b Int)(k Int)) Bool (or (<= (+ a n) b)(<= (+ b k) a)))
(define-fun ok ((a Int)(n Int)) Bool (and (<= 0 a)(< (+ a n) 18446744073709551616)))
(assert (and (<= 0 l)(< l 28)(<= 0 i)(< i 128)(<= 0 j)(< j 8)(<= 0 g)(< g 18992)(<= 0 c)(< c 151936)
 (ok o 69736)(ok (- s 80) 992)(ok m 1192099840)(ok logits 607744)(= (mod s 16) 0)
 (sep o 69736 (- s 80) 992)(sep o 69736 m 1192099840)(sep o 69736 logits 607744)
 (sep (- s 80) 992 m 1192099840)(sep (- s 80) 992 logits 607744)(sep logits 607744 m 1192099840)))
(define-fun layerbase () Int (+ 311164928 (* l 31461888)))
"""
    q = {
        "terminal_weights_after_last_layer": "(= (+ 311164928 (* 28 31461888)) (- 1192099840 2048))",
        "true_layer_size": "(= (+ 25170432 6291456) 31461888)",
        "terminal_norm_and_tied_extents": "(and (<= 311164928 (- 1192099840 2048))(= (* 2 151936 1024) 311164928))",
        "frame_saves_and_outptr": "(and (sep (+ s 288) 24 (+ s 816) 96)(sep (+ s 288) 24 (+ s 16) 8)(sep (- s 80) 80 s 912))",
        "complete_residual_lanes": "(and (<= 0 (+ (* 8 i) j))(< (+ (* 8 i) j) 1024)(= (= (- 1024 (* 8 i)) 8) (= i 127))(= (* 128 8) 1024))",
        "every_logit_span_and_rank": "(and (<= 0 (+ (* 8 g) j))(< (+ (* 8 g) j) 151936)(= (* 8 18992) 151936)(= (= (- 151936 (* 8 g)) 8) (= g 18991))(= (< c (* 8 (+ g 1))) (or (< c (* 8 g)) (<= (* 8 g) c (+ (* 8 g) 7)))))",
    }
    for n, off, size in [
        ("post_attention_norm", 0xC00A00, 2048),
        ("gate", 0xC01200, 0x600000),
        ("up", 0x1201200, 0x600000),
        ("down", 0x1801200, 0x600000),
    ]:
        q[n + "_weight_bounds"] = (
            f"(and (<= layerbase (+ layerbase {off}))(<= (+ layerbase {off} {size}) (+ layerbase 31461888))(<= (+ layerbase 31461888) (- 1192099840 2048)))"
        )
    for n, off, rows, cols in [
        ("gate", 0xC01200, 3072, 1024),
        ("up", 0x1201200, 3072, 1024),
        ("down", 0x1801200, 1024, 3072),
    ]:
        q[n + "_parameter_coordinates"] = (
            f"(=> (and (<= 0 row)(< row {rows})(<= 0 chan)(< chan {cols})) (and (= {cols} (* 8 {cols // 8}))(<= (+ layerbase {off}) (+ layerbase {off} (* row {cols * 2}) (* 2 chan)))(<= (+ layerbase {off} (* row {cols * 2}) (* 2 chan) 2) (+ layerbase {off} {rows * cols * 2}))))"
        )
    regions = [
        ("hidden", 104, 4096),
        ("norm", 4200, 4096),
        ("down", 32872, 4096),
        ("gate", 36968, 12288),
        ("up", 49256, 12288),
    ]
    for n, x, k in regions:
        q[n + "_owner_extent"] = (
            f"(and (<= 0 {x})(<= (+ {x} {k}) 69736)(sep (+ o {x}) {k} s 912)(sep (+ o {x}) {k} logits 607744))"
        )
    for i, (n, x, k) in enumerate(regions):
        for n2, y, h in regions[i + 1 :]:
            q[n + "_apart_from_" + n2] = f"(sep (+ o {x}) {k} (+ o {y}) {h})"
    ans = solve(
        solver,
        prefix
        + "(check-sat)\n"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in q.values()),
    )
    if ans != ["sat"] + ["unsat"] * len(q):
        raise ValueError("invalid candidate range: " + str(dict(zip(q, ans[1:]))))
    return list(q)
