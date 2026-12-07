#!/usr/bin/env python3
"""Verify the linked BF16 matvec by induction on its rows and eight-column groups."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile

from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from matvec_machine import (
    ENTRY,
    EXIT,
    FNS,
    FOLD,
    GROUP,
    MEM,
    PANIC,
    ROW,
    State,
    add,
    bv,
    extract,
    pack,
    shl,
    sub,
    word_at,
    write_word,
)

PROLOGUE_END = ENTRY + 8
DECL = (
    "(set-logic QF_AUFBV)\n"
    + FNS
    + f"(declare-const mem {MEM})\n"
    + "".join(
        f"(declare-const {name} (_ BitVec 64))\n"
        for name in [
            *(f"x{i}" for i in range(31)),
            "sp",
            "wp",
            "ip",
            "out",
            "offset",
            "ipos",
            "left",
            "total",
            "stride",
            "r",
            "rows",
            "wbase",
            "probe",
        ]
    )
    + "".join(f"(declare-const q{i} (_ BitVec 128))\n" for i in range(32))
)


def eq(a, b):
    return f"(= {a} {b})"


def both(*xs):
    return "(and " + " ".join(xs) + ")" if xs else "true"


def intact(state, regs):
    return both(*(eq(state.x[i], f"x{i}") for i in regs))


def footprints(actual, wanted):
    if len(actual) != len(wanted) or any(s != t for (_, s), (_, t) in zip(actual, wanted)):
        return "false"
    return both(*(eq(a, b) for (a, _), (b, _) in zip(actual, wanted)))


def cuts(code):
    groups = {}

    def save(name, state, pre, claims):
        groups[name] = (state, pre, claims)

    s = State(code, ENTRY).run({PROLOGUE_END})
    where = sub("sp", 16)
    save(
        "spill",
        s,
        "true",
        {
            "frame_base": both(eq(s.sp, where), eq(s.x[29], where)),
            "saved_fp_lr": eq(
                s.mem, write_word(write_word("mem", where, 8, "x29"), add(where, 8), 8, "x30")
            ),
            "only_spills": footprints(s.stores, [(where, 8), (add(where, 8), 8)]),
            "every_other_byte": f"(=> {both(*(f'(distinct probe {add(where, i)})' for i in range(16)))} (= (select {s.mem} probe) (select mem probe)))",
            "arguments_and_nonvolatiles": intact(s, [*range(5), *range(19, 29), 30]),
        },
    )
    s = State(code, PROLOGUE_END).run({ROW}, [False, True])
    d = "x0"
    pre = both(
        eq(word_at("mem", d, 8), bv(2)),
        eq(word_at("mem", add(d, 8), 8), "wp"),
        eq(word_at("mem", add(d, 16), 8), "total"),
    )
    save(
        "entry",
        s,
        pre,
        {
            "bf16_dispatch": both(*s.guard),
            "weights_and_length": both(eq(s.x[12], "wp"), eq(s.x[8], "total")),
            "stride_groups": both(eq(s.x[13], shl("x2", 1)), eq(s.x[10], f"(bvlshr x2 {bv(3)})")),
            "row_zero": both(eq(s.x[11], bv(0)), eq(s.x[14], bv(0)), eq(s.q[0], bv(0, 128))),
            "entry_reads": footprints(s.reads, [(d, 8), (add(d, 8), 8), (add(d, 16), 8)]),
            "entry_frame": both(eq(s.mem, "mem"), intact(s, [1, 2, 3, 4, *range(19, 31)])),
        },
    )
    s = State(code, ROW).run({GROUP})
    save(
        "row_start",
        s,
        "true",
        {
            "eight_positive_zeros": both(eq(s.q[1], bv(0, 128)), eq(s.q[2], bv(0, 128))),
            "row_pointers_and_rank": both(eq(s.x[0], "x11"), eq(s.x[15], "x1"), eq(s.x[16], "x10")),
            "row_preservation": both(
                eq(s.mem, "mem"),
                eq(s.q[0], "q0"),
                intact(s, [1, 2, 3, 4, 8, 10, 11, 12, 13, 14, *range(19, 31)]),
            ),
        },
    )
    safe = f"(bvule {add('offset', 16)} total)"
    for label, dest, choices in (
        ("group_continue", GROUP, [False, True]),
        ("group_last", FOLD, [False, False]),
        ("short_weights", PANIC, [True]),
    ):
        s = State(code, GROUP)
        s.x[0], s.x[8], s.x[12], s.x[15], s.x[16] = "offset", "total", "wp", "ipos", "left"
        s.run({dest}, choices)
        if dest == PANIC:
            save(
                label,
                s,
                "true",
                {
                    "error_guard": eq(both(*s.guard), f"(not {safe})"),
                    "range_arguments": both(
                        eq(s.x[0], "offset"), eq(s.x[9], add("offset", 16)), eq(s.x[8], "total")
                    ),
                    "failed_before_read": str(not s.reads and not s.stores).lower(),
                },
            )
            continue
        last = eq("left", bv(1))
        rank = last if dest == FOLD else f"(not {last})"
        checks = {
            "guard": eq(both(*s.guard), both(safe, rank)),
            "group_addresses": footprints(
                s.reads, [(add("wp", "offset"), 16), ("ipos", 16), (add("ipos", 16), 16)]
            ),
            "next_cursors": both(
                eq(s.x[15], add("ipos", 32)),
                eq(s.x[16], sub("left", 1)),
                eq(s.x[0], add("offset", 16)),
            ),
            "group_frame": both(
                eq(s.mem, "mem"),
                eq(s.q[0], "q0"),
                eq(s.x[8], "total"),
                eq(s.x[12], "wp"),
                intact(s, [1, 2, 3, 4, 10, 11, 13, 14, *range(19, 31)]),
            ),
        }
        for j in range(8):
            v, lane = (2 if j < 4 else 1), j % 4
            p = add(add("wp", "offset"), 2 * j)
            weight = pack([bv(0, 16), f"(select mem {p})", f"(select mem {add(p, 1)})"])
            value = word_at("mem", add("ipos", 4 * j), 4)
            expected = f"(fa {extract('q' + str(v), 32 * lane, 32)} (fm {value} {weight}))"
            checks[f"lane_{j}"] = eq(extract(s.q[v], 32 * lane, 32), expected)
        save(label, s, "true", checks)
    for label, dest, choice in (("row_continue", ROW, True), ("row_last", EXIT, False)):
        s = State(code, FOLD)
        s.q[0] = bv(0, 128)
        s.x[3], s.x[4], s.x[11], s.x[13], s.x[14] = "out", "rows", "offset", "stride", "r"
        s.run({dest}, [choice])
        lanes = [extract("q" + str(v), 32 * i, 32) for v in (2, 1) for i in range(4)]
        value = f"(fa {lanes[0]} {bv(0, 32)})"
        for lane in lanes[1:]:
            value = f"(fa {value} {lane})"
        target = add("out", shl("r", 2))
        last = eq(add("r", 1), "rows")
        other = both(*(f"(distinct probe {add(target, i)})" for i in range(4)))
        save(
            label,
            s,
            "true",
            {
                "row_loop_guard": eq(both(*s.guard), f"(not {last})" if choice else last),
                "new_row": both(eq(s.x[14], add("r", 1)), eq(s.x[11], add("offset", "stride"))),
                "ordered_fold": eq(word_at(s.mem, target, 4), value),
                "other_bytes": f"(=> {other} (= (select {s.mem} probe) (select mem probe)))",
                "one_output_store": footprints(s.stores, [(target, 4)]),
                "next_row_inputs": both(
                    eq(s.q[0], bv(0, 128)),
                    eq(s.x[3], "out"),
                    eq(s.x[4], "rows"),
                    eq(s.x[13], "stride"),
                    intact(s, [1, 2, 8, 10, 12, *range(19, 31)]),
                ),
            },
        )
    s = State(code, PANIC).run({0xB95330})
    save(
        "slice_failure",
        s,
        "true",
        {
            "real_helper_arguments": both(eq(s.x[0], "x0"), eq(s.x[1], "x9"), eq(s.x[2], "x8")),
            "real_link_and_frame": both(
                eq(s.x[30], bv(0xB3F940)), eq(s.mem, "mem"), intact(s, range(19, 30))
            ),
        },
    )
    s = State(code, EXIT).run({"return"})
    save(
        "return",
        s,
        "true",
        {
            "original_fp_lr": both(
                eq(s.x[29], word_at("mem", "sp", 8)), eq(s.x[30], word_at("mem", add("sp", 8), 8))
            ),
            "stack_and_frame": both(
                eq(s.sp, add("sp", 16)), eq(s.mem, "mem"), intact(s, range(19, 29))
            ),
            "only_reloads": footprints(s.reads, [("sp", 8), (add("sp", 8), 8)]),
        },
    )
    return groups


def discharge(code, solver, selection=None):
    results = {}
    for name, (state, pre, claims) in cuts(code).items():
        if selection is not None:
            if selection[0] != name:
                continue
            claims = {selection[1]: claims[selection[1]]}
        setup = DECL + "\n".join(state.defs) + f"\n(assert {pre})(check-sat)\n"
        questions = "".join(f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in claims.values())
        feasible, *reply = solve(solver, setup + questions)
        if feasible != "sat" or len(reply) != len(claims):
            raise ValueError(f"infeasible or incomplete {name} proof")
        results[name] = dict(zip(claims, reply))
    return results


def loop_geometry(solver):
    base = """(set-logic QF_NIA)
(declare-const G Int)(declare-const R Int)(declare-const r Int)(declare-const g Int)
(declare-const p Int)(declare-const i Int)(declare-const o Int)(declare-const s Int)
(declare-const local Int)(declare-const old Int)(declare-const tr Int)(declare-const tg Int)(declare-const d Int)
(define-fun end () Int 18446744073709551616)
(define-fun bytes () Int (* 16 G R))
(define-fun stride () Int (* 16 G))
(define-fun offset () Int (+ (* r stride) (* 16 g)))
(define-fun visited ((row Int)(group Int)) Bool (or (< tr row) (and (= tr row) (< tg group))))
(define-fun readable ((a Int)(n Int)) Bool (and (<= 0 a) (< (+ a n) end)))
(define-fun separated ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
(assert (and (> G 0) (> R 0) (< bytes end) (<= 0 r) (< r R) (<= 0 g) (< g G)))
(assert (and (readable p bytes) (readable i (* 32 G)) (readable o (* 4 R)) (readable s 16) (readable d 24)))
(assert (and (separated o (* 4 R) p bytes) (separated o (* 4 R) i (* 32 G))
             (separated o (* 4 R) s 16) (separated s 16 p bytes) (separated s 16 i (* 32 G)) (separated s 16 d 24)))
(assert (and (<= 0 tr) (< tr R) (<= 0 tg) (< tg G)))
"""
    goals = {
        "weight_guard_and_no_wrap": "(and (<= 0 offset) (<= (+ offset 16) bytes) (< (+ p offset 16) end))",
        "input_bounds": "(and (<= i (+ i (* 32 g))) (<= (+ (* 32 g) 32) (* 32 G)))",
        "group_rank": "(and (= (- (- G g) 1) (- G (+ g 1))) (>= (- G g 1) 0) (= (= (- G g) 1) (= (+ g 1) G)))",
        "row_rank": "(and (>= (- R r 1) 0) (= (= (+ r 1) R) (= (- R r) 1)))",
        "next_group": "(= (+ offset 16) (+ (* r stride) (* 16 (+ g 1))))",
        "next_row": "(= (+ (* r stride) stride) (* (+ r 1) stride))",
        "row_starts_at_group_zero": "(= (+ (* r stride) (* 16 0)) (* r stride))",
        "row_major_weight": "(= (+ offset (* 2 local)) (* 2 (+ (* r (* 8 G)) (* 8 g) local)))",
        "width_and_counts_fit": "(and (< (* 8 G) end) (< stride end) (< R end) (< (+ r 1) end) (< (+ g 1) end))",
        "last_row_last_group": "(=> (and (= (+ r 1) R) (= (+ g 1) G)) (= (+ offset 16) bytes))",
        "empty_visited_prefix": "(not (visited 0 0))",
        "one_group_visited": "(= (visited r (+ g 1)) (or (visited r g) (and (= r tr) (= g tg))))",
        "no_duplicate_group": "(=> (and (= r tr) (= g tg)) (not (visited r g)))",
        "row_reset_preserves_visited": "(= (visited r G) (visited (+ r 1) 0))",
        "whole_matrix_visited": "(visited R 0)",
        "row_written_once": "(and (= (< tr (+ r 1)) (or (< tr r) (= tr r))) (=> (= r tr) (not (< tr r))))",
        "saved_frame_preserves_descriptor": "(=> (and (<= 0 local) (< local 24)) (or (< (+ d local) s) (>= (+ d local) (+ s 16))))",
        "previous_outputs_intact": "(=> (and (<= 0 old) (< old r)) (separated (+ o (* 4 r)) 4 (+ o (* 4 old)) 4))",
        "store_preserves_inputs_and_spills": "(and (separated (+ o (* 4 r)) 4 i (* 32 G)) (separated (+ o (* 4 r)) 4 p bytes) (separated (+ o (* 4 r)) 4 s 16))",
    }
    q = "".join(f"(push)(assert (not {g}))(check-sat)(pop)" for g in goals.values())
    feasible, *results = solve(solver, base + "(check-sat)\n" + q)
    if feasible != "sat" or results != ["unsat"] * len(goals):
        raise ValueError(f"matrix geometry or termination failed {dict(zip(goals, results))}")
    return list(goals)


def mutations(code, caller_code, solver):
    from matvec_caller import caller

    m = [
        ("halve_row_stride", 0xB3F834, 0xAA0203ED, "entry", "stride_groups"),
        ("reuse_previous_accumulator", 0xB3F840, 0x6F00E401, "row_start", "eight_positive_zeros"),
        ("skip_group_endpoint", 0xB3F854, 0x91002009, "group_continue", "next_cursors"),
        ("reject_exact_weight_end", 0xB3F85C, 0x54000682, "group_last", "guard"),
        ("wrong_input_pair", 0xB3F898, 0xACC115F0, "group_last", "lane_0"),
        ("misplaced_weight_byte", 0xB3F888, 0x4F3754A5, "group_last", "lane_2"),
        ("use_other_packed_half", 0xB3F890, 0x4EA61C83, "group_last", "lane_4"),
        ("multiply_wrong_vector", 0xB3F89C, 0x6E23DCC4, "group_last", "lane_0"),
        ("add_to_other_chain", 0xB3F8A8, 0x4E24D422, "group_continue", "lane_0"),
        ("fold_duplicate_lane", 0xB3F8B4, 0x5E140444, "row_last", "ordered_fold"),
        ("move_row_start_by_one", 0xB3F8B8, 0x9100056B, "row_continue", "new_row"),
        ("store_other_lane", 0xB3F8EC, 0xBC2E7862, "row_continue", "ordered_fold"),
        ("continue_after_last_row", 0xB3F8F8, 0x54FFFA40, "row_last", "row_loop_guard"),
    ]
    results = {}
    for name, pc, word, group, claim in m:
        candidate = bytearray(code)
        struct.pack_into("<I", candidate, pc - ENTRY, word)
        if discharge(candidate, solver, (group, claim)) != {group: {claim: "sat"}}:
            raise ValueError(f"mutation {name} survived {group}.{claim}")
        results[name] = f"{group}.{claim}"
    for name, pc, word, group, claim in [
        ("query_from_wrong_input", 0xB3E400, 0x8B1B0281, "query", "complete_call_abi"),
        ("truncate_key_weights", 0xB3E420, 0x52A0021B, "key", "all_matrix_bytes"),
        ("value_uses_key_slice", 0xB3E460, 0x72A00808, "value", "packed_slice"),
        ("overwrite_query_with_value", 0xB3E478, 0x52840D08, "value", "complete_call_abi"),
    ]:
        candidate = bytearray(caller_code)
        struct.pack_into("<I", candidate, pc - 0xB3DCFC, word)
        if caller(candidate, solver, (group, claim)) != {group: {claim: "sat"}}:
            raise ValueError(f"caller mutation {name} survived {group}.{claim}")
        results[name] = f"{group}.{claim}"
    return results


def run(elf, solver, controls):
    from check_norm_body import run as norm
    from matvec_caller import caller, buffers

    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service image")
    parent = norm(elf, solver, False)
    layout = json.loads((HERE / "matvec-layout.json").read_text())
    layout["slice_fail"] = json.loads((HERE / "norm-call-layout.json").read_text())["slice_fail"]
    layout["model_step"] = json.loads((HERE / "embedding-layout.json").read_text())["model_step"]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, layout)
        code = (d / "matvec.bin").read_bytes()
        step = (d / "model_step.bin").read_bytes()
    parts = discharge(code, solver)
    links = caller(step, solver)
    if set(links) != {"query", "key", "value"} or any(
        v != "unsat" for grp in [*parts.values(), *links.values()] for v in grp.values()
    ):
        raise ValueError("false machine or projection-caller claim")
    fp = (
        (HERE / "norm_fp.smt2").read_text()
        + "\n(assert (not (= (canonical (add a #x00000000)) (canonical (add #x00000000 a)))))(check-sat)"
    )
    if solve(solver, fp) != ["unsat"]:
        raise ValueError("invalid first-fold operand reversal")
    shape_q = """(set-logic QF_BV)
(declare-const g (_ BitVec 64))(assert (bvult g #x1000000000000000))
(define-fun cols () (_ BitVec 64) (bvmul g #x0000000000000008))
(assert (not (and (= (bvlshr cols #x0000000000000003) g)
                  (= (bvshl cols #x0000000000000001) (bvmul g #x0000000000000010)))))
(check-sat)"""
    if solve(solver, shape_q) != ["unsat"]:
        raise ValueError("native width / stride conversion failed")
    return {
        "unsigned_shape_conversion": "unsat",
        "elf_sha256": digest,
        "matvec_sha256": layout["matvec"]["sha256"],
        "source_weight_model_sha256": hashlib.sha256(
            (ROOT / "src/weights.rs").read_bytes()
        ).hexdigest(),
        "checked_norm_inputs": parent["whole_trace_queries"],
        "fp32_laws": parent["z3_laws"] + ["canonical_add_positive_zero_order"],
        "native_cuts": parts,
        "induction_and_geometry": loop_geometry(solver),
        "caller": links,
        "caller_frames": buffers(solver),
        "controls": mutations(code, step, solver) if controls else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
