"""The four inlined stable, overlapping combining-class insertion loops."""

from bpe_machine import le, regs, scaled, ult
from first_max_machine import app, bv, eq, join
from nfc_machine import SC, SCRATCH, either, frame, loads, negate, paths
from prefill_machine import Stack, narrow, plus, rd, widen
from text_machine import store_list

CC = 0xAD3389
SINGLE = 0xB3C17C
ROWS = 810
# Each LLVM-unrolled insertion has separate cursors and addresses.
# Dispatch, after class lookup, comparison loop, after predecessor lookup, commit.
INSERT = [
    (0xB3FD10, 0xB3FD28, 0xB3FD68, 0xB3FD84, 0xB3FDC4),
    (0xB3FDDC, 0xB3FDF4, 0xB3FE40, 0xB3FE5C, 0xB3FEEC),
    (0xB3FF10, 0xB3FF28, 0xB3FF78, 0xB3FF94, 0xB40014),
    (0xB40048, 0xB4005C, 0xB40094, 0xB400AC, 0xB40100),
]
PANIC = {
    0xB407E4,
    0xB407FC,
    0xB408FC,
    0xB4085C,
    0xB408B8,
    0xB40818,
    0xB408D4,
    0xB40820,
    0xB408F8,
    0xB40858,
    0xB4089C,
}


def insertions(p, c):
    initial = frame(p)
    for n, (dispatch, back, head, previous, commit) in enumerate(INSERT, 1):
        pos = plus("base", n - 1)
        stem = "ordered_" + str(n) + "_"
        cp = narrow("cp", 32)
        below = join(
            le(bv(n), "parts"),
            le("parts", bv(4)),
            le(SC, bv(2**61 - 1)),
            le("base", SC),
            le("parts", app("bvsub", SC, "base")),
        )

        def state(pc, n=n, cp=cp):
            q = initial.at(pc)
            q.x[22] = SCRATCH
            q.x[23] = SC
            q.x[24] = "base"
            q.x[28] = "parts"
            q.x[27] = bv(CC) if n in (1, 4) else plus("base", 1)
            q.x[20] = (
                "pending2" if n == 1 else widen(cp, 32) if n == 2 else plus("base", 2)
            )
            q.x[19] = widen(cp, 32) if n == 1 else "r19"
            q.x[21] = "textptr" if n == 1 else plus("base", 3)
            q.stack[40, 64] = "textptr"
            q.stack[36, 32] = cp if n == 3 else narrow("r3", 32)
            q.stack[32, 32] = cp if n == 4 else narrow("r4", 32)
            return q

        def cursor(q, i, n=n):
            kv = {21: i}
            if n == 2:
                kv[25] = plus(i, -1)
            if n in (3, 4):
                kv[25] = scaled(SCRATCH, i)
                kv[27 if n == 3 else 20] = plus(i, -1)
            return kv

        def common(q, n=n, cp=cp):
            return join(
                regs(q, {22: SCRATCH, 23: SC, 24: "base", 28: "parts"}),
                regs(q, {19: widen(cp, 32), 20: "pending2"})
                if n == 1
                else regs(q, {20: widen(cp, 32), 27: plus("base", 1)})
                if n == 2
                else regs(q, {20: plus("base", 2)})
                if n == 3
                else "true",
                eq(q.read(Stack(36), 32), cp if n == 3 else narrow("r3", 32)),
                eq(q.read(Stack(32), 32), cp if n == 4 else narrow("r4", 32)),
                eq(q.read(Stack(40), 64), "textptr"),
            )

        def cls(q, ret, hit):
            q.x[:19] = [f"r{k}" for k in range(19)]
            q.x[30] = bv(ret)
            idx = app("bvmul", "row", bv(2))
            q.x[0] = bv(int(hit))
            q.x[1] = idx if hit else "r1"
            addr = plus(scaled(bv(CC), idx), 4)
            v = rd(addr, 32) if hit else bv(0, 32)
            return v, addr

        q = state(dispatch)
        q.path({SINGLE})
        c.case(
            stem + "class_call",
            q,
            below,
            "true",
            regs(q, {0: bv(CC), 1: bv(6480), 2: bv(2), 3: widen(cp, 32), 30: bv(back)}),
            common(q),
            loads(q, []),
            store_list(q, []),
            eq(q.read(Stack(40), 64), "textptr"),
        )
        for hit in (False, True):
            q = state(back)
            v, addr = cls(q, back, hit)
            domain = join(
                below, ult("row", bv(ROWS)), ult(bv(0, 32), v) if hit else "true"
            )
            for b in paths(q, {head, commit}, PANIC):
                test = join(*b.conditions)
                if b.pc in PANIC:
                    c.add(stem + "class_safe", domain, test, "false")
                    continue
                enter = join(ult(bv(0), pos), ult(bv(0, 32), v))
                need = b.pc == head
                c.add(
                    stem + "class_choice",
                    domain,
                    test,
                    enter if need else negate(enter),
                    common(b),
                    store_list(b, []),
                )
                # Some copies avoid loading the class value at index zero.
                want_reads = [] if not hit or not b.loads else [(addr, 32)]
                c.add(stem + "class_load", domain, test, loads(b, want_reads))
                live = cursor(b, pos) if need else {21: pos}
                if need:
                    live[25 if n == 1 else 26] = widen(v, 32)
                c.add(stem + "initial_cursor", domain, test, regs(b, live))
        i = "i"
        in_loop = join(below, ult(bv(0), i), le(i, pos))
        q = state(head)
        for k, v in cursor(q, i).items():
            q.x[k] = v
        q.x[25 if n == 1 else 26] = "class"
        q.path({SINGLE})
        dst = scaled(SCRATCH, i)
        src = scaled(SCRATCH, plus(i, -1))
        word = rd(src, 32)
        c.case(
            stem + "predecessor_call",
            q,
            in_loop,
            "true",
            loads(q, [(src, 32)]),
            store_list(q, []),
            common(q),
            regs(
                q,
                {
                    0: bv(CC),
                    1: bv(6480),
                    2: bv(2),
                    3: widen(word, 32),
                    30: bv(previous),
                    26 if n == 1 else 19: widen(word, 32),
                },
            ),
        )
        for hit in (False, True):
            q = state(previous)
            for k, v in cursor(q, i).items():
                q.x[k] = v
            q.x[25 if n == 1 else 26] = "class"
            q.x[26 if n == 1 else 19] = widen(word, 32)
            v, addr = cls(q, previous, hit)
            dom = join(
                in_loop,
                ult("row", bv(ROWS)),
                le("class", bv(255)),
                ult(bv(0), "class"),
                ult(bv(0, 32), v) if hit else "true",
            )
            shift = ult(narrow("class", 32), v)
            for b in paths(q, {head, commit}, PANIC):
                guard = join(*b.conditions)
                if b.pc in PANIC:
                    c.add(stem + "shift_safe", dom, guard, "false")
                    continue
                moved = any(not isinstance(ptr, Stack) for ptr, _, _ in b.stores)
                j = plus(i, -1) if moved else i
                tests = [
                    shift if moved else negate(shift),
                    common(b),
                    loads(b, [(addr, 32)] if hit else []),
                    store_list(b, [(dst, 32, word)] if moved else []),
                ]
                if b.pc == head:
                    tests.extend(
                        [
                            ult(bv(0), j),
                            regs(b, cursor(b, j)),
                            regs(b, {25 if n == 1 else 26: "class"}),
                        ]
                    )
                else:
                    tests.extend(
                        [either(negate(shift), eq(j, bv(0))), regs(b, {21: j})]
                    )
                c.add(stem + "stable_shift", dom, guard, *tests)
                c.reach(
                    stem
                    + (
                        "keep"
                        if not moved
                        else ("shift_next" if b.pc == head else "shift_first")
                    ),
                    dom,
                    guard,
                )
        q = state(commit)
        q.x[21] = i
        dom = join(below, le(i, pos))
        addr = scaled(SCRATCH, i)
        ends = {0xB3FB14} | ({INSERT[n][0]} if n < 4 else set())
        for b in paths(q, ends, PANIC):
            g = join(*b.conditions)
            if b.pc in PANIC:
                c.add(stem + "commit_safe", dom, g, "false")
                continue
            done = b.pc == 0xB3FB14
            c.add(
                stem + "commit_value",
                dom,
                g,
                eq("parts", bv(n)) if done else ult(bv(n), "parts"),
                loads(b, []),
                store_list(b, [(addr, 32, cp)]),
            )
            c.add(
                stem + "unconsumed_parts",
                dom,
                g,
                eq(b.read(Stack(36), 32), cp if n == 3 else narrow("r3", 32)),
                eq(b.read(Stack(32), 32), cp if n == 4 else narrow("r4", 32)),
                eq(b.read(Stack(40), 64), "textptr"),
            )
            if done:
                c.add(
                    stem + "next_scalar",
                    dom,
                    g,
                    regs(
                        b,
                        {
                            21: "textptr",
                            24: plus("base", n),
                            22: SCRATCH,
                            23: SC,
                            27: bv(CC),
                        },
                    ),
                )
            elif n == 1:
                c.add(
                    stem + "next_part",
                    dom,
                    g,
                    regs(b, {24: "base", 27: plus("base", 1), 20: q.x[20]}),
                )
            elif n == 2:
                c.add(
                    stem + "next_part",
                    dom,
                    g,
                    regs(b, {24: "base", 20: plus("base", 2), 27: plus("base", 1)}),
                )
            elif n == 3:
                c.add(
                    stem + "next_part",
                    dom,
                    g,
                    regs(
                        b,
                        {
                            24: "base",
                            21: plus("base", 3),
                            20: plus("base", 2),
                            27: bv(CC),
                        },
                    ),
                )
