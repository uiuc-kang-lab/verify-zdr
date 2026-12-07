"""Cache length, position rollover and attention ABI for an arbitrary layer."""

from check_kv import DECL
from check_large_zero import solve
from check_matvec import both, eq, footprints
from kv_cuts import ATTENTION, DONE, CacheCut
from matvec_machine import add, word_at, write_word
from transition import bv


def finish(code, solver, *, concrete_witness=False):
    decl = DECL + "".join(
        f"(declare-const {v} (_ BitVec 64))" for v in ("layer", "pos")
    )
    obj = lambda off: add("obj", off)
    sp = lambda off: add("sp", off)
    saved = lambda off: word_at("mem", sp(off), 8)
    common = both(
        eq(word_at("mem", obj(24), 8), bv(28)),
        eq(saved(88), obj(40)),
        eq(saved(128), "pos"),
        f"(bvult layer {bv(28)})",
        f"(bvult pos {bv(2048)})",
        *(
            f"(distinct {obj(40 + i)} {sp(128 + j)})"
            for i in range(8)
            for j in range(8)
        ),
    )
    if concrete_witness:
        # A bad two-position increment already fails at position zero. Pinning a
        # real separated layout gives the solver a small mutation counterexample.
        common = both(
            common,
            eq("obj", bv(0x41000000)),
            eq("sp", bv(0x50000000)),
            eq("pos", bv(0)),
        )
    result = {}
    for terminal in (False, True):
        s = CacheCut(code, DONE)
        s.x[8], s.x[19], s.x[25], s.x[26] = "pos", "obj", obj(8296), "layer"
        s.go({ATTENTION, ATTENTION + 4}, [not terminal])
        args = [
            obj(24),
            "layer",
            "pos",
            obj(8296),
            bv(2048),
            obj(61544),
            bv(2048),
            obj(24680),
        ]
        phase = eq("layer", bv(27))
        if not terminal:
            phase = f"(not {phase})"
        root = "mem"
        stores = []
        if terminal:
            root = write_word(root, obj(40), 8, add("pos", 1))
            stores.append((obj(40), 8))
        pending = bv(0) if terminal else add("layer", 1)
        expected = write_word(write_word(root, obj(48), 8, pending), "sp", 8, bv(2048))
        stores.extend([(obj(48), 8), ("sp", 8)])
        claims = {
            "selected_branch": both(*s.guard),
            "full_register_abi": both(*(eq(a, b) for a, b in zip(s.x, args))),
            "new_position_pending_and_stack_argument": eq(s.mem, expected),
            "only_expected_stores": footprints(s.stores, stores),
            "actual_link": both(eq(s.x[30], bv(0xB3F044)), eq(bv(s.pc), bv(ATTENTION))),
            "outer_live": both(
                eq(s.sp, "sp"),
                eq(s.x[22], bv(24680)),
                *(eq(s.x[i], f"x{i}") for i in (20, 21, 23, 24, 27, 28, 29)),
                eq(s.x[25], obj(8296)),
                eq(s.x[26], "layer"),
            ),
        }
        q = (
            decl
            + "\n".join(s.defs)
            + f"(assert {common})(assert {phase})(check-sat)"
            + "".join(
                f"(push)(assert (not {v}))(check-sat)(pop)" for v in claims.values()
            )
        )
        replies = solve(solver, q)
        if replies[0] != "sat" or len(replies) != 1 + len(claims):
            raise ValueError("infeasible cache finish")
        result["rollover" if terminal else "next_layer"] = dict(
            zip(claims, replies[1:], strict=True)
        )
    return result


def geometry(solver):
    domain = """(set-logic QF_LIA)
(declare-const cap Int)(declare-const pos Int)(declare-const layer Int)(declare-const j Int)
(declare-const t Int)(declare-const at Int)(declare-const channel Int)(declare-const head Int)
(define-fun first () Int (* (+ (* pos 28) layer) 2048))
(define-fun endword () Int (+ first 2048))
(define-fun total () Int (* cap 28 2048))
(define-fun published ((n Int)) Bool (<= (* first 4) t (- (* (+ first n) 4) 1)))
(define-fun position () Int (ite (= layer 27) (+ pos 1) pos))
(define-fun pending () Int (ite (= layer 27) 0 (+ layer 1)))
(define-fun key () Int (+ (* (+ (* at 28) layer) 2048) (* (div head 2) 128) channel))
(assert (and (<= 1 cap 2048) (<= 0 pos) (< pos cap) (<= 0 layer 27) (<= 0 j 2047)
 (<= 0 at pos) (<= 0 channel 127) (<= 0 head 15) (<= 0 t) (< t (* total 4))))
"""
    goals = {
        "complete_record_fits": "(and (< pos cap) (<= 0 first) (<= endword total) (< total 18446744073709551616))",
        "every_word_passes_guard": "(< (+ first j) total)",
        "next_word_rank": "(and (= (+ first j 1) (+ first (+ j 1))) (= (= (+ j 1) 2048) (= j 2047)))",
        "one_word_publication": "(= (published (+ j 1)) (or (published j) (<= (* (+ first j) 4) t (- (* (+ first j 1) 4) 1))))",
        "complete_record_and_neighbors": "(and (not (published 0)) (= (published 2048) (<= (* first 4) t (- (* endword 4) 1))))",
        "used_matches_next_state": "(= endword (* (+ (* position 28) pending) 2048))",
        "allowed_rollover": "(and (<= 0 pending 27) (<= 0 position cap) (= (= position cap) (and (= layer 27) (= (+ pos 1) cap))))",
        "all_current_and_prior_head_addresses": "(and (<= 0 key) (< key endword) (< (+ key 1024) endword) (=> (= at pos) (and (<= first key) (< key (+ first 1024)))))",
        "last_legal_record_and_layer": "(=> (and (= pos (- cap 1)) (= layer 27)) (= endword total))",
    }
    ans = solve(
        solver,
        domain
        + "(check-sat)"
        + "".join(f"(push)(assert (not {x}))(check-sat)(pop)" for x in goals.values()),
    )
    if ans != ["sat"] + ["unsat"] * len(goals):
        raise ValueError(f"cache/attention geometry {ans}")
    return list(goals)
