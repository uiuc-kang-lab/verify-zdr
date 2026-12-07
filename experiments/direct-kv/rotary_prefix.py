"""Derive the candidate's head interpreter inputs from the public and layer entries."""

from check_large_zero import solve
from matvec_machine import add, sub, word_at
from numerical_caller import Caller, LAYER_BYTES, MODEL_START, WEIGHTS
from publish_proof import both, eq, field, footprint, le, lo
from rotary_machine import profile, seed
from head_path import Address, ROPE
from transition import bv


def run(code, entries, solver, selection=None):
    m = profile(entries)
    model = seed(m)
    pc = m.STEP
    embed, mat = (int(entries[n]["pc"], 16) for n in ("embedding", "matvec"))
    symbols = [
        "sp",
        "owner",
        "model",
        "layer",
        "pos",
        "cap",
        "token",
        "logits",
        *(f"x{i}" for i in range(31)),
    ]
    decl = (
        "(set-logic QF_AUFBV)\n(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n"
        + "".join(f"(declare-const {n} (_ BitVec 64))\n" for n in symbols)
    )
    slot = lambda i: add("sp", i)
    obj = lambda i: add("owner", i)
    idx = f"(bvshl pos {bv(7)})"
    layer = add("model", add(bv(MODEL_START), f"(bvmul layer {bv(LAYER_BYTES)})"))
    row = add(bv(ROPE), f"(bvshl pos {bv(9)})")
    base = {
        "stack": slot(16),
        "obj": "owner",
        "model": sub(layer, MODEL_START),
        "rope": row,
        "index": idx,
        "layer": "layer",
        "position": "pos",
        "logits": "logits",
    }

    def term(x):
        if isinstance(x, int):
            return bv(x)
        if not isinstance(x, Address):
            raise ValueError("unrecognized symbolic head field")
        return add(base[x.region], bv(x.offset))

    pre = [
        lo("layer", bv(28)),
        lo("pos", "cap"),
        le("cap", bv(2048)),
        lo("token", bv(151936)),
        le("sp", slot(912)),
        le("owner", obj(69736)),
        f"(or {le(slot(912), 'owner')} {le(obj(69736), 'sp')})",
        field("owner", 8, bv(2)),
        field(obj(8), 8, "model"),
        field(obj(16), 8, bv(WEIGHTS)),
    ]
    results = {}

    def save(name, s, additional, goals):
        if selection and name != selection[0]:
            return
        if selection:
            goals = {selection[1]: goals[selection[1]]}
        script = (
            decl
            + "\n".join(s.defs)
            + f"\n(assert {both(*pre, *additional)})(check-sat)\n"
            + "".join(
                f"(push)(assert (not {a}))(check-sat)(pop)\n" for a in goals.values()
            )
        )
        feasible, *ans = solve(solver, script)
        if feasible != "sat" or len(ans) != len(goals):
            raise ValueError("invalid rotary prefix " + name)
        results[name] = dict(zip(goals, ans, strict=True))

    def gprs(s, numbers):
        return both(*(eq(s.x[i], term(model.regs[i])) for i in numbers))

    def cells(s, offsets):
        return both(
            *(
                eq(
                    word_at(s.mem, slot(k), 8),
                    term(model.slots[Address("stack", k - 16)]),
                )
                for k in offsets
            )
        )

    s = Caller(code, pc)
    s.sp = slot(912)
    s.x[:4] = ["owner", "token", "logits", bv(151936)]
    s.trace(embed, [True, False, False, False, True, False])
    save(
        "public_entry",
        s,
        [field(obj(40), 8, "pos"), field(obj(96), 8, "cap")],
        {
            "guards": both(*s.guard),
            "first_nonvolatiles": both(
                gprs(s, [19, 20]), eq(s.x[21], obj(16384)), eq(s.x[22], slot(288))
            ),
            "permanent_slots": cells(s, [16, 88, 152]),
            "separate_owner_reads": footprint(
                s.reads, [(obj(n), 8) for n in (40, 96, 0, 8, 16)]
            ),
        },
    )
    s = Caller(code, pc + 0xEC)
    s.x[19], s.x[20], s.x[21], s.x[22] = "owner", slot(288), obj(16384), slot(288)
    s.trace(pc + 0x1E4, [])
    specs = {
        "position_vector_registers": gprs(s, [19, 20, 24, 25, 26, 27, 28]),
        "original_position_read": str(s.store_count_at_reads == [0]).lower(),
        "layer_zero": eq(s.x[22], bv(0)),
        "table_row_in_image": both(
            le(bv(ROPE), row), le(add(row, 512), bv(ROPE + 1048576))
        ),
        "index_upper": lo(idx, bv(262144)),
        "index_last_lane": f"(=> {le('x0', bv(126))} (= (bvlshr (bvadd {idx} x0) {bv(18)}) {bv(0)}))",
    }
    for addr in model.slots:
        off = addr.offset + 16
        if off not in [16, 88, 152, 184, 200]:
            specs["saved_" + str(off)] = cells(s, [off])
    save("embedding_return", s, [field(slot(152), 8, "pos")], specs)
    s = Caller(code, pc + 0x1E4)
    live = (19, 20, 24, 25, 26, 27, 28)
    for i in live:
        s.x[i] = term(model.regs[i])
    s.x[22] = "layer"
    s.trace(m.NORM, [False, True, False])
    save(
        "any_layer_norm",
        s,
        [],
        {
            "bf16_guards": both(*s.guard),
            "all_live_registers": gprs(s, [*live, 22, 23]),
            "tag_index": cells(s, [184, 200]),
            "separate_owner_reads": footprint(
                s.reads, [(obj(n), 8) for n in (16, 0, 8)]
            ),
            "only_layer_state_stores": footprint(
                s.stores, [(slot(n), 8) for n in (184, 200, 296, 304, 288)]
            ),
        },
    )
    for name, start, stop in [
        ("query", 0x6F8, 0x71C),
        ("key", 0x720, 0x750),
        ("value", 0x754, 0x77C),
    ]:
        s = Caller(code, pc + start)
        for i in [*live, 22, 23]:
            s.x[i] = term(model.regs[i])
        if name == "value":
            s.x[21] = bv(2097152)
        s.trace(mat, [])
        save(
            name,
            s,
            [field(slot(176), 8, obj(20584))],
            {
                "all_live_registers": gprs(s, [*live, 22, 23]),
                "return_link": eq(s.x[30], bv(pc + stop + 4)),
                "only_descriptor_stores": footprint(
                    s.stores,
                    [
                        (slot(n), 8)
                        for n in (
                            (296, 304, 288) if name == "query" else (288, 296, 304)
                        )
                    ],
                ),
                "source_loaded_before_any_store": str(
                    not any(s.store_count_at_reads)
                ).lower(),
            },
        )
    return results
