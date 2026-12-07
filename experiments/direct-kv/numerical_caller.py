"""Actual successful BF16 public-entry and layer Q/K/V call interfaces."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_SFT_LSL
from check_large_zero import solve
from matvec_machine import add, sub, word_at
from publish_machine import Path
from publish_proof import both, eq, field, footprint, le, lo
from transition import bv

WEIGHTS = 1192099840
LAYER_BYTES = 31461888
MODEL_START = 311164928


class Caller(Path):
    def __init__(self, code, pc):
        super().__init__(code, pc)
        self.store_count_at_reads = []

    def load(self, addr, size):
        # The per-cut footprints below place these loads in the disjoint owner,
        # or (for the one stack load) before every store in the trace.
        self.store_count_at_reads.append(len(self.stores))
        self.reads.append((addr, size))
        return self.node(word_at("mem", addr, size), size * 8)

    def step(self, choices):
        i = self.ins[self.pc]
        op, a = i.mnemonic, i.operands
        if op not in (
            "bl",
            "movk",
            "b.lo",
            "b.hi",
            "lsl",
            "mul",
            "adrp",
            "mvn",
            "ands",
        ):
            return super().step(choices)
        here = self.pc
        self.pcs.append(here)
        self.pc += 4
        if op == "bl":
            self.x[30] = bv(self.pc)
            self.pc = a[0].imm
        elif op in ("b.lo", "b.hi"):
            cond = (
                f"(not {self.carry})"
                if op == "b.lo"
                else both(self.carry, f"(not {self.zero})")
            )
            take = next(choices)
            self.guard.append(cond if take else f"(not {cond})")
            if take:
                self.pc = a[0].imm
        else:
            reg = self.reg(i, a[0].reg)
            val = lambda n: self.get(self.reg(i, a[n].reg))
            if op == "movk":
                if a[1].type != ARM64_OP_IMM or a[1].shift.type not in (
                    0,
                    ARM64_SFT_LSL,
                ):
                    raise ValueError("unsupported MOVK")
                sh = a[1].shift.value
                mask = 0xFFFF << sh
                result = f"(bvor (bvand {val(0)} {bv(~mask)}) {bv(a[1].imm << sh)})"
            elif op == "adrp":
                result = bv(a[1].imm)
            elif op == "mvn":
                result = f"(bvnot {val(1)})"
            elif op == "ands":
                result = f"(bvand {val(1)} {bv(a[2].imm)})"
                self.zero, self.carry = eq(result, bv(0)), "false"
            elif op == "lsl":
                result = f"(bvshl {val(1)} {bv(a[2].imm)})"
            else:
                result = f"(bvmul {val(1)} {val(2)})"
            self.write_reg(reg, result)


def checks(code, entries):
    step, embed, norm, matrix = (
        int(entries[n]["pc"], 16) for n in ("model_step", "embedding", "norm", "matvec")
    )
    params = (
        "owner",
        "model",
        "layer",
        "token",
        "pos",
        "cap",
        "probe",
        *(f"x{i}" for i in range(31)),
        "sp",
    )
    decl = (
        "(set-logic QF_AUFBV)\n(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n"
        + "".join(f"(declare-const {v} (_ BitVec 64))\n" for v in params)
    )
    results = {}

    def save(name, s, pre, goals):
        results[name] = (
            decl + "\n".join(s.defs) + f"\n(assert {both(*pre)})(check-sat)\n",
            goals,
        )

    def sep(a, n, b, m):
        return f"(or {le(add(a, n), b)} {le(add(b, m), a)})"

    def bounded(p, n):
        return le(p, add(p, n))

    owner, size = "owner", 69736
    s = Caller(code, step)
    s.x[:4] = [owner, "token", "x2", bv(151936)]
    f = sub("sp", 912)
    pre = [
        lo("token", bv(151936)),
        lo("pos", "cap"),
        le("cap", bv(2048)),
        bounded(f, 912),
        bounded(owner, size),
        sep(f, 912, owner, size),
        field(add(owner, 40), 8, "pos"),
        field(add(owner, 96), 8, "cap"),
        field(owner, 8, bv(2)),
        field(add(owner, 8), 8, "model"),
        field(add(owner, 16), 8, bv(WEIGHTS)),
    ]
    s.trace(embed, [True, False, False, False, True, False])
    rec = add(f, 288)
    argv = (rec, "token", add(owner, 104), bv(1024))
    saves = [
        (add(f, off + i * 8), 8)
        for off in [816, 832, 848, 864, 880, 896]
        for i in range(2)
    ]
    save(
        "entry_embedding",
        s,
        pre,
        {
            "all_guards": both(*s.guard),
            "only_owner_reads": footprint(
                s.reads, [(add(owner, n), 8) for n in (40, 96, 0, 8, 16)]
            ),
            "complete_arguments": both(*(eq(s.x[i], v) for i, v in enumerate(argv))),
            "descriptor": both(
                *(
                    eq(word_at(s.mem, add(rec, k), 8), v)
                    for k, v in [(0, bv(2)), (8, "model"), (16, bv(MODEL_START))]
                )
            ),
            "active_frame_and_return": both(eq(s.sp, f), eq(s.x[30], bv(step + 0xEC))),
            "live_across_embedding": both(
                eq(s.x[19], owner),
                eq(s.x[21], add(owner, 16384)),
                eq(s.x[22], rec),
                eq(word_at(s.mem, add(f, 152), 8), "pos"),
            ),
            "only_stack_writes": footprint(
                s.stores,
                [
                    *saves,
                    (add(f, 88), 8),
                    (add(f, 152), 8),
                    (add(f, 16), 8),
                    (add(f, 296), 8),
                    (add(f, 304), 8),
                    (rec, 8),
                ],
            ),
        },
    )
    # The checked embedding preserves X19, X21, X22, SP and its caller's
    # frame. Execute all instructions from the actual return through layer 0.
    s = Caller(code, step + 0xEC)
    s.x[19], s.x[21], s.x[22] = owner, add(owner, 16384), add("sp", 288)
    s.trace(step + 0x1E4, [])
    if s.store_count_at_reads != [0]:
        raise ValueError("position reload no longer precedes setup stores")
    setup_offsets = [
        120,
        176,
        168,
        72,
        80,
        64,
        104,
        112,
        136,
        208,
        216,
        128,
        48,
        56,
        32,
        40,
        24,
        224,
        232,
    ]
    save(
        "first_layer_setup",
        s,
        [field(add("sp", 152), 8, "pos"), lo("pos", bv(2048))],
        {
            "only_position_read": footprint(s.reads, [(add("sp", 152), 8)]),
            "all_setup_writes": footprint(
                s.stores, [(add("sp", n), 8) for n in setup_offsets]
            ),
            "owner_layer_and_vectors": both(
                eq(s.x[19], owner),
                eq(s.x[22], bv(0)),
                eq(s.x[25], bv(4200)),
                eq(s.x[27], add(owner, 8296)),
            ),
            "saved_key_value": both(
                eq(word_at(s.mem, add("sp", 120), 8), add(owner, 16488)),
                eq(word_at(s.mem, add("sp", 176), 8), add(owner, 20584)),
            ),
        },
    )

    # The common BF16 layer entry receives live X19 (owner), X22 (layer),
    # X25 (the normalization output offset) and X27 (query destination).
    def start(off):
        s = Caller(code, step + off)
        s.x[19], s.x[22], s.x[25], s.x[27] = owner, "layer", bv(4200), add(owner, 8296)
        return s

    s = start(0x1E4)
    rec = add("sp", 288)
    layer = add("model", add(bv(MODEL_START), f"(bvmul layer {bv(LAYER_BYTES)})"))
    pre = [
        lo("layer", bv(28)),
        bounded("sp", 912),
        bounded(owner, size),
        sep("sp", 912, owner, size),
        field(owner, 8, bv(2)),
        field(add(owner, 8), 8, "model"),
        field(add(owner, 16), 8, bv(WEIGHTS)),
    ]
    s.trace(norm, [False, True, False])

    def desc(s, wt, n):
        return both(
            *(
                eq(word_at(s.mem, add(rec, k), 8), v)
                for k, v in [(0, bv(2)), (8, wt), (16, bv(n))]
            )
        )

    def args(s, vals):
        return both(*(eq(s.x[i], v) for i, v in enumerate(vals)))

    save(
        "layer_norm",
        s,
        pre,
        {
            "all_guards": both(*s.guard),
            "only_owner_reads": footprint(
                s.reads, [(add(owner, n), 8) for n in (16, 0, 8)]
            ),
            "only_stack_writes": footprint(
                s.stores, [(add("sp", n), 8) for n in (184, 200, 296, 304, 288)]
            ),
            "arguments": args(
                s, [add(owner, 104), bv(1024), rec, add(owner, 4200), bv(1024)]
            ),
            "layer_norm_weight_slice": desc(s, layer, 2048),
            "actual_return": eq(s.x[30], bv(step + 0x6F8)),
            "surviving_layer_pointer": eq(s.x[23], layer),
            "descriptor_tag_register": eq(s.x[22], bv(2)),
            "next_call_live": both(
                eq(s.x[19], owner),
                eq(s.x[25], bv(4200)),
                eq(s.x[27], add(owner, 8296)),
                eq(s.sp, "sp"),
            ),
        },
    )
    for name, start_off, call, weight_off, length, dest, rows in [
        ("query", 0x6F8, 0x71C, 2048, 4194304, 8296, 2048),
        ("key", 0x720, 0x750, 4196352, 2097152, 16488, 1024),
        ("value", 0x754, 0x77C, 6293504, 2097152, 20584, 1024),
    ]:
        s = start(start_off)
        s.x[22], s.x[23] = bv(2), layer
        pre = [lo("layer", bv(28)), bounded("sp", 912)]
        if name == "value":
            s.x[21] = bv(2097152)
            pre.append(field(add("sp", 176), 8, add(owner, 20584)))
        s.trace(matrix, [])
        if s.store_count_at_reads != ([0] if name == "value" else []):
            raise ValueError("matrix argument load followed a write")
        save(
            name,
            s,
            pre,
            {
                "stack_reads": footprint(
                    s.reads, [(add("sp", 176), 8)] if name == "value" else []
                ),
                "arguments": args(
                    s, [rec, add(owner, 4200), bv(1024), add(owner, dest), bv(rows)]
                ),
                "packed_weight_slice": desc(s, add(layer, weight_off), length),
                "actual_return": eq(s.x[30], bv(step + call + 4)),
                "retained_arguments": both(
                    eq(s.x[23], layer),
                    eq(s.x[19], owner),
                    eq(s.x[22], bv(2)),
                    eq(s.x[25], bv(4200)),
                    eq(s.sp, "sp"),
                ),
                "only_descriptor_writes": footprint(
                    s.stores,
                    [
                        (add(rec, j), 8)
                        for j in ([8, 16, 0] if name == "query" else [0, 8, 16])
                    ],
                ),
            },
        )
        if name == "key":
            results[name][1]["key_length_for_value"] = eq(s.x[21], bv(2097152))
    return results


def geometry(solver):
    model_size = 1192099840
    setup = """(set-logic QF_LIA)
(declare-const s Int)(declare-const d Int)(declare-const m Int)
(declare-const l Int)(declare-const j Int)(declare-const k Int)
(define-fun valid ((x Int)(n Int)) Bool (and (<= 0 x)(< (+ x n) 18446744073709551616)))
(define-fun sep ((x Int)(n Int)(y Int)(k Int)) Bool (or (<= (+ x n) y)(<= (+ y k) x)))
(assert (and (<= 0 l)(< l 28)(valid (- s 64) 976)(valid d 69736)(valid m 1192099840)
  (sep (- s 64) 976 d 69736)(sep (- s 64) 976 m 1192099840)(sep d 69736 m 1192099840)))
(define-fun base () Int (+ 311164928 (* l 31461888)))
"""
    goals = {
        "separate_owner_reads_from_stack_writes": "(=> (and (<= 0 j)(< j 69736)(<= 0 k)(< k 912)) (distinct (+ d j) (+ s k)))",
        "callee_spills_below_caller_slots": "(sep (- s 64) 64 s 912)",
        "activation_and_norm_output_disjoint": "(sep (+ d 104) 4096 (+ d 4200) 4096)",
        "descriptor_within_active_frame": "(and (<= s (+ s 288))(<= (+ s 288 24) (+ s 912)))",
    }
    for name, off, n, out, out_n in [
        ("norm", 0, 2048, 4200, 4096),
        ("query", 2048, 4194304, 8296, 8192),
        ("key", 4196352, 2097152, 16488, 4096),
        ("value", 6293504, 2097152, 20584, 4096),
    ]:
        goals[name + "_model_and_owner_extents"] = (
            f"(and (<= 0 (+ base {off}))(<= (+ base {off} {n}) {model_size})(<= 0 {out})(<= (+ {out} {out_n}) 69736))"
        )
        if name != "norm":
            goals[name + "_preserves_normalized_input"] = (
                f"(sep (+ d {out}) {out_n} (+ d 4200) 4096)"
            )
    goals["query_key_value_do_not_overlap"] = (
        "(and (sep (+ d 8296) 8192 (+ d 16488) 4096)(sep (+ d 8296) 8192 (+ d 20584) 4096)(sep (+ d 16488) 4096 (+ d 20584) 4096))"
    )
    status = solve(
        solver,
        setup
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
        ),
    )
    if status != ["sat"] + len(goals) * ["unsat"]:
        raise ValueError("caller address geometry failed")
    return list(goals)


def run(code, entries, solver, selection=None):
    results = {}
    for group, (assumptions, goals) in checks(code, entries).items():
        if selection:
            if selection[0] != group:
                continue
            goals = {selection[1]: goals[selection[1]]}
        q = "".join(
            f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
        )
        feasible, *values = solve(solver, assumptions + q)
        if feasible != "sat" or len(values) != len(goals):
            raise ValueError(f"infeasible caller cut {group}")
        results[group] = dict(zip(goals, values))
    return results
