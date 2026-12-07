"""Live registers, private stack, and progress across the three normalization stages."""

from bpe_machine import add, le, regs, scaled, ult
from first_max_machine import app, bv, eq, join
from nfc_machine import INPUT, RESULT, SC, SCRATCH, frame, loads, negate, paths
from nfc_order import CC, SINGLE
from prefill_machine import Stack, narrow, plus, rd, widen
from text_machine import store_list


def pipeline(p, c):
    template = frame(p)
    # The only new stack reads at entry are explicitly visible in frame().
    # All four components of decomposition live across the single_record call.
    t = template.at(0xB3FC30)
    t.x[19] = "cp"
    t.x[21] = "textptr"
    t.x[24] = "base"
    t.path({SINGLE})
    c.case(
        "decompose_lookup_abi",
        t,
        "true",
        "true",
        regs(
            t,
            {
                0: bv(0xAC4659),
                1: bv(49440),
                2: bv(6),
                3: widen(narrow("cp", 32), 32),
                19: "cp",
                21: "textptr",
                22: SCRATCH,
                23: SC,
                24: "base",
                27: bv(CC),
                30: bv(0xB3FC48),
            },
        ),
        loads(t, []),
        store_list(t, []),
    )
    for hit in (True, False):
        t = template.at(0xB3FC48)
        t.x[19] = "cp"
        t.x[21] = "textptr"
        t.x[24] = "base"
        idx = app("bvmul", "row", bv(6))
        addr = scaled(bv(0xAC4659), idx)
        t.x[0] = bv(int(hit))
        t.x[1] = idx if hit else "r1"
        count = rd(plus(addr, 4), 32) if hit else bv(1, 32)
        domain = join(ult("row", bv(2060)), le(bv(1, 32), count), le(count, bv(4, 32)))
        for q in paths(t, {0xB3FD04}, {0xB40528, 0xB40828, 0xB3FB14}):
            g = join(*q.conditions)
            if q.pc != 0xB3FD04:
                c.add("decomposition_pinned_rows_safe", domain, g, "false")
                continue
            for k in range(1, 5) if hit else (1,):
                d = join(domain, eq(count, bv(k, 32)))
                want = [(plus(addr, j * 4), 32) for j in range(1, k + 2)] if hit else []
                parts = [q.x[19], q.x[20], q.read(Stack(36), 32), q.read(Stack(32), 32)]
                expected = (
                    [rd(plus(addr, 8 + 4 * j), 32) for j in range(k)]
                    if hit
                    else [narrow("cp", 32)]
                )
                values = join(*(eq(narrow(v, 32), w) for v, w in zip(parts, expected)))
                c.add(
                    "decomposition_live_parts",
                    d,
                    g,
                    regs(
                        q,
                        {
                            21: "textptr",
                            22: SCRATCH,
                            23: SC,
                            24: "base",
                            27: bv(CC),
                            28: bv(k),
                        },
                    ),
                    values,
                    loads(q, want),
                    store_list(q, []),
                )
    add(INPUT, "n")
    t = template.at(0xB3FB14)
    t.x[21] = add(INPUT, "cursor")
    t.x[24] = "base"
    domain = join(
        le("cursor", "n"), le("n", bv(2**63 - 1)), le("base", SC), le(SC, bv(2**61 - 1))
    )
    for q in paths(t, {0xB40128, 0xB3FB20}):
        c.case(
            "input_finished" if q.pc == 0xB40128 else "input_continue",
            q,
            domain,
            eq("cursor", "n") if q.pc == 0xB40128 else ult("cursor", "n"),
            regs(
                q,
                {21: add(INPUT, "cursor"), 22: SCRATCH, 23: SC, 24: "base", 27: bv(CC)},
            ),
            loads(q, []),
            store_list(q, []),
        )
    t = template.at(0xB3FD04)
    t.x[19] = "cp"
    t.x[21] = "textptr"
    t.x[24] = "base"
    t.x[28] = "parts"
    d = join(
        le("base", SC), le(SC, bv(2**61 - 1)), le(bv(1), "parts"), le("parts", bv(4))
    )
    for q in paths(t, {0xB3FD10, 0xB404E8}):
        fits = le("parts", app("bvsub", SC, "base"))
        c.case(
            "all_parts_fit" if q.pc == 0xB3FD10 else "reject_entire_scalar",
            q,
            d,
            fits if q.pc == 0xB3FD10 else negate(fits),
            regs(
                q,
                {
                    19: "cp",
                    21: "textptr",
                    22: SCRATCH,
                    23: SC,
                    24: "base",
                    27: bv(CC),
                    28: "parts",
                },
            ),
            loads(q, []),
            store_list(q, []),
        )
    # Ordinary calling context always enters the proved native code via BL.
    # The empty slice has a separate short-circuit ahead of the first byte.
    t = template.at(0xB404D8)
    t.x[8] = RESULT
    t.path({None})
    from nfc_machine import preserved

    c.case(
        "empty_publication",
        t,
        "true",
        "true",
        preserved(t),
        loads(t, []),
        store_list(t, [(plus(RESULT, 8), 64, bv(0)), (RESULT, 8, bv(0, 8))]),
    )


def geometry(solver):
    from check_utf8_byte_step import solve

    # Natural loop induction at the abstract-slice/physical-byte boundary.
    p = "(set-logic QF_LIA)" + "".join(
        f"(declare-const {v} Int)"
        for v in [
            "a",
            "cap",
            "total",
            "i",
            "k",
            "j",
            "w",
            "n",
            "sc",
            "oc",
            "used",
            "off",
        ]
    )
    limit = 2**64
    goals = {
        "input_scalar_in_slice": f"(and (<= 0 a) (< (+ a cap) {limit}) (<= 0 i) (<= (+ i k) cap) (<= 0 j) (< j k) (not (< (+ a i j) (+ a cap))))",
        "scratch_word_span": f"(and (<= 0 a) (< (+ a (* 4 cap)) {limit}) (<= 0 i) (< i cap) (<= 0 j) (< j 4) (not (and (<= a (+ a (* 4 i) j)) (< (+ a (* 4 i) j) (+ a (* 4 cap))))))",
        "output_scalar_span": f"(and (<= 0 a) (< (+ a cap) {limit}) (<= 0 used cap) (<= 1 k (- cap used)) (<= 0 j) (< j k) (not (< (+ a used j) (+ a cap))))",
        "composition_never_writes_unread": "(and (<= 0 j) (< j w) (<= w i) (< i n) (not (and (< j (+ i 1)) (< w (+ i 1)))))",
        "ordered_shift_terminates": "(and (<= 1 i) (<= i used) (< used cap) (not (and (<= 0 (- i 1)) (< (- i 1) i) (< i cap))))",
        "consumed_scalar_terminates": "(and (<= 0 i) (<= 1 k 4) (<= (+ i k) total) (not (< (- total (+ i k)) (- total i))))",
        "compose_or_output_terminates": "(and (<= 0 i) (< i total) (not (and (<= (+ i 1) total) (< (- total (+ i 1)) (- total i)))))",
    }
    return solve(solver, p, goals)
