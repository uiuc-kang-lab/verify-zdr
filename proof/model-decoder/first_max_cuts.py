"""Exact A64 cutpoints, ranked loads and packed return interpreted by the real caller."""

from check_norm_call import VOCAB
from first_max_machine import State, app, bv, eq, extend, indexed, join, low
from output_projection import discharge

ENTRY, SCAN, SEED, UPDATE, FINISH = 0xB3B708, 0xB3B718, 0xB3B730, 0xB3B794, 0xB3B7D0
CALL, LINK = 0xB0DF90, 0xB0DFA0
N = bv(VOCAB)
WORD_LAWS = """(define-fun finite ((v (_ BitVec 32))) Bool (bvult (bvand v #x7fffffff) #x7f800000))
(define-fun scorekey ((v (_ BitVec 32))) (_ BitVec 32)
 (ite (= v #x80000000) #x80000000 (ite (bvslt v #x00000000) (bvnot v) (bvor v #x80000000))))
"""
DECL = (
    """(set-logic QF_AUFBV)
(declare-const mem (Array (_ BitVec 64) (_ BitVec 32)))
(declare-const sp (_ BitVec 64))(declare-const base (_ BitVec 64))(declare-const i (_ BitVec 64))
(declare-const best (_ BitVec 64))(declare-const key (_ BitVec 32))(declare-const raw (_ BitVec 32))
(declare-const initial_z Bool)(declare-const initial_c Bool)
"""
    + WORD_LAWS
    + "".join(f"(declare-const x{j} (_ BitVec 64))" for j in range(31))
)


def cut(program, pc, stops, choices, regs):
    s = State(program, pc)
    for r, v in regs.items():
        s.x[r] = v
    return s.run(stops, choices)


def complete(s, initial):
    return {
        "no_memory_writes": str(not s.writes and s.mem == "mem").lower(),
        "untouched_abi": join(
            eq(s.sp, "sp"),
            *(
                eq(s.x[j], initial.get(j, f"x{j}"))
                for j in [*range(1, 8), *range(16, 31)]
            ),
        ),
        **(
            {"original_return": eq(s.ret, "x30")}
            if s.ret is not None
            else {"scores_base": eq(s.x[0], initial[0])}
        ),
    }


def groups(fn, gen, include_paths=False):
    out = {}
    paths = {}

    def add(name, s, pre, cond, regs, other):
        path = join(*s.conditions)
        paths[name] = (pre, path)
        out[name] = (
            pre,
            {
                "exact_guard": eq(path, cond),
                **{
                    k: app("=>", path, v)
                    for k, v in {**complete(s, regs), **other}.items()
                },
            },
        )

    def load(s, a):
        return (
            eq(s.reads[0][0], a)
            if len(s.reads) == 1 and s.reads[0][1] == 32
            else "false"
        )

    def stateargs():
        return {0: "base", 1: N}

    notfinite = app("not", app("finite", "raw"))
    val = app("scorekey", "raw")
    idx = indexed("base", "i")
    nxt = app("bvadd", "i", bv(1))
    more = app("bvult", nxt, N)
    end = eq(nxt, N)
    regs = stateargs()
    s = cut(fn, ENTRY, {SCAN}, [False], regs)
    add(
        "entry",
        s,
        "true",
        "true",
        regs,
        {
            "index_zero": eq(s.x[9], bv(0)),
            "mask": eq(s.x[10], bv(0x7F800000)),
            "error_word": eq(s.x[8], bv(0xA01)),
            "no_read": str(not s.reads).lower(),
        },
    )
    regs = {**stateargs(), 8: bv(0xA01), 9: "i", 10: bv(0x7F800000)}
    domain = join(app("bvult", "i", N), eq(app("select", "mem", idx), "raw"))
    for name, dec, stops, condition in [
        ("first_nonfinite", [True], {None}, notfinite),
        ("scan_next", [False, True], {SCAN}, join(app("finite", "raw"), more)),
        ("scan_end", [False, False], {SEED}, join(app("finite", "raw"), end)),
    ]:
        s = cut(fn, SCAN, stops, dec, regs)
        g = {
            "read_current": load(s, idx),
            "preserved_base_or_result": eq(s.x[0], bv(0xA01) if s.ret else "base"),
            "tag_and_mask": join(eq(s.x[8], regs[8]), eq(s.x[10], regs[10])),
        }
        if s.ret is None:
            g["exact_rank"] = join(
                eq(s.x[9], nxt), app("bvugt", nxt, "i"), app("bvule", nxt, N)
            )
        add(name, s, domain, condition, regs, g)
    # Each initial signed key path must install the exact source key at index 0.
    regs = stateargs()
    seed = join(eq(app("select", "mem", "base"), "raw"), app("finite", "raw"))
    for name, choices, cond in [
        ("minus_zero", [True, True, True], eq("raw", "#x80000000")),
        ("nonnegative", [True, False, False, True], app("bvsge", "raw", "#x00000000")),
        (
            "negative",
            [True, False, True, False],
            join(
                app("bvslt", "raw", "#x00000000"), app("distinct", "raw", "#x80000000")
            ),
        ),
    ]:
        s = cut(fn, SEED, {UPDATE}, choices, regs)
        add(
            "seed_" + name,
            s,
            seed,
            cond,
            regs,
            {
                "read_first": load(s, "base"),
                "key": eq(low(s.x[8]), val),
                "best_zero": eq(s.x[9], bv(0)),
                "next_index": eq(s.x[10], bv(1)),
                "constants": join(
                    eq(s.x[11], bv(0x7F800000)), eq(s.x[12], bv(0x80000000))
                ),
            },
        )
    regs = {
        **stateargs(),
        8: extend("key"),
        9: "best",
        10: "i",
        11: bv(0x7F800000),
        12: bv(0x80000000),
    }
    domain = join(domain, app("bvult", "best", "i"), app("finite", "raw"))
    win = app("bvugt", val, "key")
    for name, take, exitpc, cond in [
        ("rank_next", True, UPDATE, more),
        ("rank_end", False, FINISH, end),
    ]:
        s = cut(fn, UPDATE, {exitpc}, [False, take], regs)
        add(
            name,
            s,
            domain,
            cond,
            regs,
            {
                "read_current": load(s, idx),
                "first_index_on_ties": eq(s.x[9], app("ite", win, "i", "best")),
                "max_key": eq(low(s.x[8]), app("ite", win, val, "key")),
                "last_magnitude": eq(low(s.x[13]), app("bvand", "raw", "#x7fffffff")),
                "rank": join(
                    eq(s.x[10], nxt), app("bvugt", nxt, "i"), app("bvule", nxt, N)
                ),
                "live": join(
                    eq(s.x[0], "base"), eq(s.x[11], regs[11]), eq(s.x[12], regs[12])
                ),
            },
        )
    regs = {**stateargs(), 9: "best", 13: extend(app("bvand", "raw", "#x7fffffff"))}
    s = cut(fn, FINISH, {None}, [], regs)
    packed = app("bvor", bv(0xA00), app("bvshl", "best", bv(32)))
    add(
        "success",
        s,
        join(app("finite", "raw"), app("bvult", "best", N)),
        "true",
        regs,
        {"raw_result": eq(s.x[0], packed), "no_read": str(not s.reads).lower()},
    )
    # Compose the actual caller load, length, BL, error discriminator, index
    # unpacking, success write and original caller-side nonfinite error tag.
    slot = app("bvadd", "sp", bv(16))
    pointer = app(
        "concat",
        app("select", "mem", app("bvadd", slot, bv(4))),
        app("select", "mem", slot),
    )
    for label, begin, link in [
        ("prefill", 0xB0DF2C, 0xB0DF40),
        ("continuation", 0xB0DFF0, 0xB0E008),
    ]:
        t = cut(gen, begin, {0xB3DCFC}, [], {})
        out["decoder_" + label] = (
            "true",
            {
                "same_logits_pointer": eq(t.x[2], pointer),
                "model_width": eq(t.x[3], N),
                "decoder": eq(t.x[0], "x21"),
                "original_return": eq(t.x[30], bv(link)),
                "saved_logits_read": str(
                    t.reads == [(slot, 64)] and not t.writes
                ).lower(),
            },
        )
    s = cut(gen, CALL, {ENTRY}, [], {})
    out["generate_call"] = (
        "true",
        {
            "original_bl_target": str(s.pc == ENTRY).lower(),
            "logits_pointer": eq(s.x[0], pointer),
            "vocabulary_count": eq(s.x[1], N),
            "link": eq(s.x[30], bv(LINK)),
            "only_saved_pointer_read": str(
                s.reads == [(slot, 64)] and not s.writes
            ).lower(),
        },
    )
    for name, status in [("caller_success", packed), ("caller_nonfinite", bv(0xA01))]:
        err = name == "caller_nonfinite"
        s = cut(
            gen,
            LINK,
            {0xB0DDFC if err else 0xB0DFB8},
            [True] if err else [False, False],
            {0: status},
        )
        pre = (
            "true" if err else join(app("bvult", "best", N), app("bvult", "x19", "x25"))
        )
        g = {"takes_returned_tag": eq(join(*s.conditions), "true")}
        if err:
            g.update(
                error_discriminant=eq(s.x[8], bv(10)),
                no_output_write=str(not s.writes).lower(),
            )
        else:
            g.update(
                selected=eq(s.x[27], "best"),
                only_selected_word=eq(
                    s.mem, app("store", "mem", indexed("x24", "x19"), low("best"))
                ),
            )
        out[name] = (pre, g)
    return paths if include_paths else out


def prove(fn, gen, solver):
    return {
        k: discharge(DECL + "(assert " + pre + ")", [], g, solver)
        for k, (pre, g) in groups(fn, gen).items()
    }
