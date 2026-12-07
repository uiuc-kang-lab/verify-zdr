"""Native score accumulation, score storage, output zeroing and value update cuts."""

from collections import Counter

from attention_path import Path, Ptr, plus, same, binary
from check_attention_scores import domain, allof, square_root, SCALE
from check_large_zero import solve


def state(code, pc, offset):
    return Path(code, pc + offset, entry=pc, frame_size=288)


def checks(code, pc):
    # The dot loop's loads advance independently by 32 bytes. S0 already holds
    # the linked sqrt(128) return and S1 starts at positive zero.
    d = state(code, pc, 0x238)
    d.x[8], d.x[13], d.x[14] = Ptr("krow", 16), Ptr("qrow", 16), 128
    d.x[12], d.x[17], d.x[2], d.x[5] = "t", plus("pos", 1), "pos", Ptr("work")
    d.scalar(0, d.t.make("bits", SCALE))
    d.scalar(1, d.t.make("bits", 0))
    before = d.x.copy()
    d.step({pc + 0x2A8}, [True] * 15 + [False, False])
    fold = d.t.make("bits", 0)
    for i in range(128):
        fold = d.t.make(
            "add", fold, d.t.make("mul", d.t.make("krow", i), d.t.make("qrow", i))
        )
    score = d.t.make("div", fold, d.t.make("bits", SCALE))
    dot = {
        "all_128_keys_and_queries": d.reads
        == Counter({(r, 4 * i): 1 for r in ("krow", "qrow") for i in range(128)}),
        "all_16_strides": d.visits[pc + 0x238] == 16
        and d.x[13] == Ptr("qrow", 528)
        and d.x[14] == 0,
        "one_divided_score_store": d.stores
        == [(Ptr("work", binary("bvshl", "t", 2)), 4, score)]
        and not d.writes,
        "scratch_and_frame": all(
            d.x[i] == before[i] for i in range(31) if i not in (8, 13, 14)
        )
        and d.q[0][0] == d.t.make("bits", SCALE),
    }
    # MOVI and 16 STP instructions initialize all 512 bytes before record 0.
    zero = state(code, pc, 0x48C)
    zero.x[9], zero.x[0], zero.x[18] = Ptr("outrow"), 0, 2048
    zero.step({pc + 0x4D8})
    slots = {("outrow", i * 4) for i in range(128)}
    clear = {
        "every_word_positive_zero": zero.fp
        == {slot: zero.t.make("bits", 0) for slot in slots},
        "one_store_each": zero.writes == Counter(slots)
        and not zero.stores
        and not zero.reads,
    }
    # Begin with the exact real score-array load, then advance the time counter
    # and execute the complete weighted update before the record loop branch.
    v = state(code, pc, 0x540)
    v.x[9], v.x[17], v.x[5] = "t", plus("pos", 1), Ptr("work")
    v.x[10], v.x[11] = Ptr("outrow"), Ptr("vrow")
    old = v.x.copy()
    v.step({pc + 0x70C})
    outputs = {
        ("outrow", i * 4): v.t.make(
            "add",
            v.t.make("outrow", i),
            v.t.make("mul", v.t.make("vrow", i), v.t.make("weight")),
        )
        for i in range(128)
    }
    update = {
        "probability_from_time_slot": v.last_work
        == Ptr("work", binary("bvshl", "t", 2)),
        "all_128_weighted_lanes": v.fp == outputs,
        "one_store_each": v.writes == Counter(slots) and not v.stores,
        "every_source_word_once": v.reads
        == Counter({(r, 4 * i): 1 for r in ("vrow", "outrow") for i in range(128)}),
        "all_other_gprs_intact": all(v.x[i] == old[i] for i in range(31) if i != 9),
    }
    cond = f"(= {v.nz[1]} (distinct t pos))"
    branches = []
    for taken in (True, False):
        branch = state(code, pc, 0x70C)
        branch.nz = v.nz
        branch.step({pc + 0x4EC, pc + 0x710}, [taken])
        branches.append(branch.pc == pc + (0x4EC if taken else 0x710))
    update["time_backedge_and_exit"] = all(branches)
    return (
        dot,
        clear,
        update,
        {
            "score_guards": allof(d.guard),
            "next_time": same(v.x[9], plus("t", 1)),
            "repeat_iff_time_before_end": cond,
        },
    )


def run(code, sqrt, pc, solver, negative, alter):
    dot, clear, update, goals = checks(code, pc)
    if not all(all(part.values()) for part in (dot, clear, update)):
        raise ValueError(f"attention lane claim failed {dot} {clear} {update}")
    reply = solve(
        solver,
        domain()
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {x}))(check-sat)(pop)\n" for x in goals.values()
        ),
    )
    if reply != ["sat"] + len(goals) * ["unsat"]:
        raise ValueError(f"attention guard counterexample {reply}")
    control = {}
    if negative:
        for name, offset, mask, bits, group, claim in [
            (
                "dot_uses_two_queries",
                0x24C,
                31 << 5,
                2 << 5,
                0,
                "one_divided_score_store",
            ),
            (
                "weighted_add_uses_other_vector",
                0x578,
                31 << 5,
                5 << 5,
                2,
                "all_128_weighted_lanes",
            ),
        ]:
            original = int.from_bytes(code[offset : offset + 4], "little")
            alternate = alter(code, offset, (original & ~mask) | bits)
            if checks(alternate, pc)[group][claim]:
                raise ValueError(f"incorrect arithmetic survived: {name}")
            control[name] = claim
    return {
        "score": dot,
        "clear": clear,
        "weighted_update": update,
        "smt": dict(zip(goals, reply[1:])),
        "sqrt128_instructions": square_root(sqrt, solver),
        "controls": control,
    }
