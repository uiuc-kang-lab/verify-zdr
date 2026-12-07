"""Link the candidate's head and cache-record loops to the score and value cutpoints."""

import copy
from attention_path import Path, Ptr, binary, plus, same
from check_attention_scores import SCALE, SCALE_INPUT, allof, mul, shr
from softmax_scalar import f32


class Attention(Path):
    def extra(self, op, d, n, m, base):
        # The candidate stores its two FP constants individually as 32-bit GPRs.
        if op & 0xFFC00000 == 0xB9000000:
            where = plus(base, 4 * ((op >> 10) & 4095))
            self.mem(where, 4, self.x[d] & 0xFFFFFFFF, False)
            return True
        return False


def initial(code, entry):
    p = Attention(code, entry, entry=entry, frame_size=288)
    p.x[:8] = [
        Ptr("meta"),
        "layer",
        "pos",
        Ptr("query"),
        2048,
        Ptr("work"),
        2048,
        Ptr("out"),
    ]
    for k, size, val in [
        (0, 8, 28),
        (8, 8, "cap"),
        (32, 8, 2048),
        (40, 8, Ptr("cache")),
        (48, 8, mul("cap", 57344)),
        (56, 8, "used"),
        (64, 1, 1),
    ]:
        p.cells["meta", k, size] = val
    p.cells["stack", 288, 8] = 2048
    return p


def groups(code, entry, sqrt):
    groups = {}

    def save(name, s, fields):
        groups[name] = {"guard": allof(s.guard), **fields}

    p = initial(code, entry)
    pc = lambda x: entry + x
    p.step({pc(0x148)}, [False] * 3)

    def slot(s, k, n=8):
        return s.cells["stack", k, n]

    def vals(items):
        return allof([same(a, b) for a, b in items])

    def bits(x):
        return "true" if x else "false"

    save(
        "callee_entry",
        p,
        {
            "head_and_group_zero": vals([(p.x[6], 0), (p.x[23], 0)]),
            "ranges": vals(
                [
                    (p.x[28], 16),
                    (slot(p, 104), 16),
                    (p.x[17], plus("pos", 1)),
                    (p.x[25], "cap"),
                    (p.x[22], 28),
                    (p.x[18], 2048),
                    (slot(p, 64), mul("cap", 57344)),
                    (slot(p, 96), "used"),
                ]
            ),
            "base_pointers": vals(
                [
                    (slot(p, 32), Ptr("cache")),
                    (slot(p, 56), Ptr("query", 16)),
                    (slot(p, 72), Ptr("cache", plus(mul("layer", 8192), 16))),
                    (slot(p, 48), 229376),
                    (slot(p, 88), "layer"),
                    (slot(p, 112), 2048),
                ]
            ),
            "softmax_counts": vals(
                [
                    (slot(p, 16), binary("bvand", plus("pos", 1), 2**64 - 8)),
                    (slot(p, 24), plus("pos", 1)),
                    (slot(p, 8), 2048),
                ]
            ),
            "saved_sp_fp_lr": vals(
                [
                    (p.sp, Ptr("stack")),
                    (p.x[29], Ptr("stack", 192)),
                    (slot(p, 192), "x29"),
                    (slot(p, 200), "x30"),
                ]
            ),
            "sqrt_and_exp_constants": bits(
                [p.t.nodes[p.q[i][0]][1] for i in range(8, 16)]
                == [
                    f32(x)
                    for x in (
                        -103.97208404541016,
                        88.72283935546875,
                        0.041666668,
                        0.16666667,
                        -0.000001428606765330187,
                        0.008333334,
                        0.0001984127,
                        0.0013888889,
                    )
                ]
                and slot(p, 40, 4) == f32(-0.693145751953125)
                and slot(p, 44, 4) == f32(1.4426950408889634)
            ),
        },
    )
    initial_cells = p.cells.copy()
    header = p.x.copy()
    constants = [p.q[i].copy() for i in range(8, 16)]
    # Inductively replace the three varying head fields at the real loop entry.
    hq = mul("h", 512)
    kg = mul(shr("h", 1), 512)
    l = mul("layer", 8192)
    qr = Ptr("query", plus(hq, 16))
    out = Ptr("out", hq)
    p.x[6], p.x[23], p.cells["stack", 56, 8] = "h", mul("h", 64), qr
    p.segment(pc(0x148), {sqrt}, [False])
    save(
        "sqrt_call",
        p,
        {
            "radicand": bits(p.t.nodes[p.q[0][0]] == ("bits", SCALE_INPUT)),
            "actual_link": same(p.x[30], pc(0x178)),
            "head_saved": same(p.x[21], "h"),
        },
    )
    p.x[:19] = [f"x{i}" for i in range(19)]
    p.scalar(0, p.t.make("bits", SCALE))
    p.segment(pc(0x178), {pc(0x1D8)}, [False, False])
    save(
        "head_setup",
        p,
        {
            "head_and_time": vals(
                [
                    (p.x[6], plus("h", 1)),
                    (p.x[12], 0),
                    (p.x[17], plus("pos", 1)),
                    (p.x[2], "pos"),
                ]
            ),
            "cache": vals(
                [
                    (p.x[22], 28),
                    (p.x[18], 2048),
                    (p.x[15], "used"),
                    (p.x[21], "layer"),
                    (p.x[25], "cap"),
                ]
            ),
            "buffers": vals(
                [
                    (p.x[5], Ptr("work")),
                    (p.x[11], Ptr("cache", plus(plus(l, kg), 16))),
                    (p.x[10], out),
                    (p.x[9], out),
                ]
            ),
            "value_group": same(p.x[0], mul(shr("h", 1), 128)),
        },
    )
    base = copy.deepcopy(p)
    rec = plus(mul("t", 229376), l)
    p.x[12] = "t"
    p.x[11] = Ptr("cache", plus(plus(rec, kg), 16))
    p.segment(pc(0x1D8), {pc(0x238)}, [False] * 6)
    save(
        "key_record",
        p,
        {
            "query": same(p.x[13], qr),
            "key": same(p.x[8], Ptr("cache", plus(plus(rec, kg), 16))),
            "counter": same(p.x[14], 128),
            "initial_sum": bits(p.t.nodes[p.q[1][0]] == ("bits", 0)),
            "frame": bits(not p.stores),
        },
    )
    for taken in (True, False):
        s = copy.deepcopy(p)
        s.scalar(1, s.t.make("dot"))
        for j in (8, 13, 14):
            s.x[j] = f"x{j}"
        s.segment(pc(0x290), {pc(0x1D8), pc(0x2B8)}, [False, taken])
        cond = "(distinct t pos)" if taken else "(= t pos)"
        g = s.stores
        val = s.t.make("div", s.t.make("dot"), s.t.make("bits", SCALE))
        save(
            "another_score" if taken else "last_score",
            s,
            {
                "guard": f"(= {allof(s.guard)} {cond})",
                "stored_result": vals([(g[0][0], Ptr("work", mul("t", 4)))])
                if len(g) == 1 and g[0][1:] == (4, val)
                else "false",
                "advance_key": same(
                    s.x[11], Ptr("cache", plus(plus(plus(rec, kg), 16), 229376))
                ),
                "advance_time": same(s.x[12], plus("t", 1)),
            },
        )
    # The softmax block must leave the documented context and place its selected
    # weights in the score array. Its arithmetic and frame are checked separately.
    s = copy.deepcopy(base)
    for j in (8, 11, 12, 13, 14):
        s.x[j] = f"x{j}"
    s.x[9] = Ptr("outrow")
    s.segment(pc(0x48C), {pc(0x4EC)}, [False])
    save(
        "first_value",
        s,
        {
            "zero": bits(
                s.fp == {("outrow", 4 * i): s.t.make("bits", 0) for i in range(128)}
                and set(s.writes.values()) == {1}
            ),
            "time": same(s.x[9], 0),
            "first_value_address": same(s.x[8], Ptr("cache", plus(kg, 4096))),
        },
    )
    s.x[9] = "t"
    s.segment(pc(0x4EC), {pc(0x540)}, [False] * 6)
    save(
        "value_record",
        s,
        {
            "selected_input_row": same(
                s.x[11], Ptr("cache", plus(plus(rec, kg), 4096))
            ),
            "time": same(s.x[9], "t"),
            "out": same(s.x[10], out),
            "frame": bits(not s.stores),
        },
    )
    for taken in (True, False):
        z = copy.deepcopy(s)
        z.segment(pc(0x710), {pc(0x148), pc(0x83C)}, [taken])
        guard = "(distinct h (_ bv15 64))" if taken else "(= h (_ bv15 64))"
        save(
            "next_head" if taken else "all_heads",
            z,
            {
                "guard": f"(= {allof(z.guard)} {guard})",
                "query": same(slot(z, 56), Ptr("query", plus(plus(hq, 512), 16))),
                "head_counters": vals(
                    [(z.x[6], plus("h", 1)), (z.x[23], mul(plus("h", 1), 64))]
                ),
                "live_context": vals(
                    [
                        (z.x[2], "pos"),
                        (z.x[5], Ptr("work")),
                        (z.x[7], Ptr("out")),
                        (z.x[4], 2048),
                        (z.x[17], plus("pos", 1)),
                    ]
                ),
                "success": same(z.x[0], 255),
                "next_head_fixed_registers": vals(
                    [(z.x[i], header[i]) for i in (2, 4, 5, 7, 17, 18, 22, 25, 28, 29)]
                ),
                "unchanged_frame_slots": bits(
                    all(
                        z.cells[k] == v
                        for k, v in initial_cells.items()
                        if k != ("stack", 56, 8)
                    )
                ),
                "live_fp_constants": bits(z.q[8:16] == constants),
            },
        )
    z.segment(pc(0x83C), {"x30"})
    save(
        "return",
        z,
        {
            "success": same(z.x[0], 255),
            "sp_and_link": vals([(z.sp, Ptr("stack", 288)), (z.x[30], "x30")]),
            "nonvolatile": vals([(z.x[i], f"x{i}") for i in range(19, 30)]),
            "saved_simd_low_halves": bits(
                all(
                    z.q[i][:2] == [z.t.make("initial_simd", i, j) for j in range(2)]
                    for i in range(8, 16)
                )
            ),
        },
    )
    return groups
