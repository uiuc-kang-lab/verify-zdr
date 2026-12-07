"""Prove the caller descriptor, two disjoint source halves, write footprint and return."""

from check_large_zero import solve
from matvec_machine import add, sub, shl, word_at, write_word, MEM
from transition import bv
from publish_machine import Path

APPEND = 0xB3A700
STEP = 0xB3D97C


def eq(a, b):
    return f"(= {a} {b})"


def both(*a):
    return "(and " + " ".join(a) + ")" if a else "true"


def lo(a, b):
    return f"(bvult {a} {b})"


def le(a, b):
    return f"(bvule {a} {b})"


def untouched(probe, stores):
    return both(
        *(f"(distinct {probe} {add(p, i)})" for p, n in stores for i in range(n))
    )


def footprint(got, spec):
    if len(got) != len(spec):
        return "false"
    return both(*(eq(a, b) if w == v else "false" for (a, w), (b, v) in zip(got, spec)))


def field(a, n, value):
    return eq(word_at("mem", a, n), value)


VARS = [f"x{i}" for i in range(31)] + [
    "sp",
    "out",
    "key",
    "value",
    "cap",
    "used",
    "obj",
    "rec",
    "i",
    "probe",
    "lr",
    "fp",
    "owner",
    "layers",
    "layer",
    "position",
]
DECL = (
    "(set-logic QF_AUFBV)\n"
    + "".join(f"(declare-const {n} (_ BitVec 64))\n" for n in VARS)
    + f"(declare-const mem {MEM})\n"
)
CAP = [le("cap", bv(117440512)), le("used", "cap"), le(bv(2048), sub("cap", "used"))]


def obligations(code, step):
    cases = {}

    def save(name, s, pre, goals):
        cases[name] = (s, pre, goals)

    s = Path(code, APPEND).trace(APPEND + 8, [])
    base = sub("sp", 16)
    save(
        "spill",
        s,
        [],
        {
            "frame": footprint(s.stores, [(base, 8), (add(base, 8), 8)]),
            "stack": eq(s.sp, base),
            "registers": both(eq(s.x[29], base), eq(s.x[30], "x30")),
            "saved_fp_lr": eq(
                s.mem,
                write_word(write_word("mem", base, 8, "x29"), add(base, 8), 8, "x30"),
            ),
        },
    )
    # The entry facts are in post-spill memory. The declared stack/head/source
    # disjointness preserves the descriptor and the owner's fields across the spill.
    s = Path(code, APPEND + 8)
    s.x[0:2] = ["obj", "rec"]
    pre = [
        *CAP,
        field(add("obj", 24), 1, bv(1, 8)),
        field("rec", 8, "key"),
        field(add("rec", 8), 8, bv(1024)),
        field(add("rec", 16), 8, "value"),
        field(add("rec", 24), 8, bv(1024)),
        field("obj", 8, "out"),
        field(add("obj", 8), 8, "cap"),
        field(add("obj", 16), 8, "used"),
        f"(distinct key {bv(0)})",
    ]
    s.trace(APPEND + 128, [False, True, False, False])
    values = {
        0: "obj",
        1: "cap",
        8: "used",
        9: bv(1024),
        10: sub(bv(0), 1024),
        11: bv(1024),
        12: bv(2048),
        13: "out",
        14: "key",
        15: bv(0),
        16: sub("value", 4096),
    }
    save(
        "split_entry",
        s,
        pre,
        {
            "valid_route": both(*s.guard),
            "ranks_and_bases": both(*(eq(s.x[k], v) for k, v in values.items())),
            "no_payload_stores": eq(s.mem, "mem"),
        },
    )
    for name, in_key, final in [
        ("key", True, False),
        ("value", False, False),
        ("last_value", False, True),
    ]:
        s = Path(code, APPEND + 128)
        i = "i"
        used = add("used", i)
        s.x[0] = "obj"
        s.x[1] = "cap"
        s.x[8] = used
        s.x[9] = s.x[11] = bv(1024)
        s.x[10] = sub(i, 1024)
        s.x[12] = bv(2048)
        s.x[13] = "out"
        s.x[14] = "key"
        s.x[15] = i
        s.x[16] = add(sub("value", 4096), shl(i, 2))
        src = add("key", shl(i, 2)) if in_key else add("value", shl(sub(i, 1024), 2))
        dst = add("out", shl(used, 2))
        count = add("obj", 16)
        pre = [
            *CAP,
            lo(i, bv(2048)),
            lo(i, bv(1024)) if in_key else le(bv(1024), i),
            eq(i, bv(2047)) if final else lo(i, bv(2047)),
        ]
        s.trace(
            APPEND + (260 if final else 128),
            [False, False, False, final]
            if in_key
            else [True, False, False, False, final],
        )
        advance = add(used, 1)
        actual_src = s.reads[0][0]
        actual_dst = s.stores[0][0]
        actual_count = s.stores[1][0]
        image = write_word(
            write_word("mem", actual_dst, 4, word_at("mem", actual_src, 4)),
            actual_count,
            8,
            advance,
        )
        save(
            name,
            s,
            pre,
            {
                "satisfied_bounds": both(*s.guard),
                "only_read": footprint(s.reads, [(src, 4)]),
                "exact_stores": footprint(s.stores, [(dst, 4), (count, 8)]),
                "source_bits_and_count": eq(s.mem, image),
                "rank": both(
                    eq(s.x[8], advance),
                    eq(s.x[15], add(i, 1)),
                    eq(s.x[10], sub(add(i, 1), 1024)),
                    eq(s.x[16], add("value", shl(sub(add(i, 1), 1024), 2))),
                    lo(i, s.x[15]),
                ),
                "other_bytes": f"(=> {untouched('probe', s.stores)} (= (select {s.mem} probe) (select mem probe)))",
                "unchanged_arguments": both(
                    *(
                        eq(s.x[k], v)
                        for k, v in {
                            0: "obj",
                            1: "cap",
                            9: bv(1024),
                            11: bv(1024),
                            12: bv(2048),
                            13: "out",
                            14: "key",
                        }.items()
                    )
                ),
            },
        )
    s = Path(code, APPEND + 260).trace(None, [])
    save(
        "return",
        s,
        [field("sp", 8, "fp"), field(add("sp", 8), 8, "lr")],
        {
            "success": eq(s.x[0], bv(255)),
            "restored": both(
                eq(s.x[29], "fp"),
                eq(s.x[30], "lr"),
                eq(s.pc, "lr"),
                eq(s.sp, add("sp", 16)),
            ),
            "no_store": eq(s.mem, "mem"),
        },
    )
    # Native instructions write these two pointers once in the prologue. The
    # descriptor construction later consumes the live pointers at these slots.
    s = Path(step, STEP + 272)
    s.x[19] = "owner"
    s.trace(STEP + 328, [])
    k = add("owner", 16488)
    v = add("owner", 20584)
    g = {
        "two_frame_slots": footprint(
            s.stores, [(add("sp", 120), 8), (add("sp", 176), 8)]
        ),
        "stored_owners": eq(
            s.mem,
            write_word(write_word("mem", add("sp", 120), 8, k), add("sp", 176), 8, v),
        ),
    }
    save("owner_pointer_setup", s, [], g)
    s = Path(step, STEP + 4696)
    s.x[19] = "owner"
    s.x[22] = "layer"
    r = add("sp", 288)
    pre = [
        field(add("owner", 32), 8, "layers"),
        field(add("owner", 40), 8, "position"),
        field(add("sp", 120), 8, k),
        field(add("sp", 176), 8, v),
    ]
    s.trace(STEP + 4724, [])
    image = "mem"
    for j, z in enumerate([k, bv(1024), v, bv(1024)]):
        image = write_word(image, add(r, 8 * j), 8, z)
    save(
        "descriptor",
        s,
        pre,
        {
            "two_borrowed_vectors": eq(s.mem, image),
            "equal_position_flag": eq(s.zero, eq("position", "layers")),
            "outside_bytes": f"(=> {untouched('probe', s.stores)} (= (select {s.mem} probe) (select mem probe)))",
        },
    )
    s = Path(step, STEP + 4724)
    s.x[19] = "owner"
    s.x[22] = "layer"
    s.zero = eq("position", "layers")
    pre = [
        f"(distinct layers position)",
        field(add("owner", 48), 8, "layer"),
        field(add("owner", 56), 8, bv(2048)),
    ]
    s.trace(STEP + 4760, [False, False, False])
    call = step[s.pc]
    save(
        "descriptor_at_bl",
        s,
        pre,
        {
            "success_guards": both(*s.guard),
            "descriptor_preserved": eq(s.mem, "mem"),
            "arguments": both(eq(s.x[0], add("owner", 64)), eq(s.x[1], r)),
            "linked_callee": str(
                call.mnemonic == "bl" and call.operands[0].imm == APPEND
            ).lower(),
        },
    )
    return cases


def check(code, step, solver, selected=None):
    out = {}
    for n, (s, pre, props) in obligations(code, step).items():
        if selected and n != selected[0]:
            continue
        if selected:
            props = {selected[1]: props[selected[1]]}
        text = DECL + "\n".join(s.defs) + f"\n(assert {both(*pre)})(check-sat)\n"
        text += "".join(
            f"(push)(assert (not {v}))(check-sat)(pop)\n" for v in props.values()
        )
        ans = solve(solver, text)
        if len(ans) != len(props) + 1 or ans[0] != "sat":
            raise ValueError(f"vacuous/incomplete cut {n}")
        out[n] = dict(zip(props, ans[1:]))
    return out
