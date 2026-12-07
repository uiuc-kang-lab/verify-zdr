"""Native normalization row decoding and scratch-capacity checks before ordered insertion."""

from chat_format_cuts import a, bank, le, lt, same, stores, sub
from first_max_machine import app, bv, eq, join
from encode_machine import EncodeTrace
from prefill_machine import Stack, narrow, plus, rd, widen


def decomposition(p):
    cases = {}

    def put(name, t, pre, guard="true", writes=(), **facts):
        cases["decomposition_" + name] = (
            pre,
            join(*t.conditions),
            guard,
            dict(writes=stores(t, writes), **facts),
        )

    def init(pc):
        t = EncodeTrace(p, pc)
        t.sp = Stack(0)
        t.x[29] = Stack(48)
        return t

    base, cc = 0xAC4659, 0xAD3389
    q = init(0xB3FC30)
    q.x[19] = "cp"
    q.execute(0xB3C17C)
    put(
        "lookup",
        q,
        "true",
        abi=bank(
            q,
            {
                0: bv(base),
                1: bv(49440),
                2: bv(6),
                3: widen(narrow("cp", 32), 32),
                30: bv(0xB3FC48),
            },
        ),
    )
    q = init(0xB3FC48)
    q.x[0] = bv(0)
    q.x[19] = "cp"
    q.execute(0xB3FD04, [0xB3FC48])
    put("absent_keeps_scalar", q, "true", scalar=bank(q, {28: bv(1), 19: "cp"}))
    # single_record returns a word index equal to 6 * row. Frame offsets 36
    # and 32 contain the third and fourth scalar respectively.
    index = app("bvmul", "lo", bv(6))
    row = a(bv(base), app("bvshl", index, bv(2)))
    vals = [rd(plus(row, j * 4), 32) for j in range(1, 6)]
    for n in range(1, 5):
        q = init(0xB3FC48)
        q.x[0] = bv(1)
        q.x[1] = index
        q.store(Stack(32), 32, narrow("r18", 32))
        q.store(Stack(36), 32, narrow("r17", 32))
        q.stores.clear()
        targets = [
            pc
            for min_n, pc in [(2, 0xB3FC98), (3, 0xB3FCFC), (4, 0xB3FEDC)]
            if n >= min_n
        ]
        q.execute(0xB3FD04, targets)
        results = [(narrow(q.x[19], 32), vals[1])]
        if n >= 2:
            results.append((narrow(q.x[20], 32), vals[2]))
        if n >= 3:
            results.append((q.read(Stack(36), 32), vals[3]))
        if n >= 4:
            results.append((q.read(Stack(32), 32), vals[4]))
        put(
            "row_" + str(n),
            q,
            join(lt("lo", bv(2060)), le(bv(1, 32), vals[0]), le(vals[0], bv(4, 32))),
            eq(vals[0], bv(n, 32)),
            parts=same(*results),
            count=bank(q, {28: bv(n)}),
        )
    for ok in (False, True):
        q = init(0xB3FD04)
        q.x[19] = "cp"
        q.x[23] = "sc"
        q.x[24] = "occupied"
        q.x[27] = bv(cc)
        q.x[28] = "count"
        q.execute(0xB3C17C if ok else 0xB404E8, [] if ok else [0xB3FD0C])
        remaining = sub("sc", "occupied")
        put(
            "available" if ok else "capacity_error",
            q,
            join(le("occupied", "sc"), le(bv(1), "count"), le("count", bv(4))),
            le("count", remaining) if ok else lt(remaining, "count"),
            abi=bank(
                q,
                {
                    0: bv(cc),
                    1: bv(6480),
                    2: bv(2),
                    3: widen(narrow("cp", 32), 32),
                    30: bv(0xB3FD28),
                },
            )
            if ok
            else "true",
        )
    t = EncodeTrace(p, 0xB3FAB0)
    t.sp = Stack(144)
    t.x[1] = bv(0)
    t.x[8] = "res"
    t.execute(None, [0xB3FAD0])
    put(
        "empty_normalize_return",
        t,
        "true",
        writes=[(plus("res", 8), 64, bv(0)), ("res", 8, bv(0, 8))],
        restore=same(
            (t.sp, Stack(144)),
            (t.ret, "r30"),
            *[(t.x[i], f"r{i}") for i in range(19, 31)],
        ),
    )
    return cases
