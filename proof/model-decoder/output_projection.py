"""A64 layer-zero output projection, residual loop and following BF16 norm calls."""

import struct
from collections import Counter

from check_kv import DECL as CACHE_DECL
from check_large_zero import solve
from check_matvec import DECL as MAT_DECL
from check_matvec import both, eq, footprints
from check_norm_call import WEIGHTS, declared
from head_path import Heads, prefix
from kv_copy import MEMCPY
from kv_cuts import ATTENTION, BEGIN, DONE, GUARD, CacheCut
from kv_cuts import LOOP as CACHE_LOOP
from matvec_caller import after_return
from matvec_machine import ENTRY, State, add, extract, pack, word_at, write_word
from norm_call_path import NORM, STEP, Address, Trace, equal
from transition import bv, signed

ATTENTION_RETURN = 0xB3F044
PROJECTION_RETURN = 0xB3F06C
LOOP = 0xB3F074
NORM_SETUP = 0xB3F09C
NORM_RETURN = 0xB3F184
OUT, PROJECTED, HIDDEN = 24680, 32872, 104
OUTPUT_WEIGHTS = WEIGHTS + 2 * 4195328
NEXT_NORM_WEIGHTS = WEIGHTS + 2 * 6292736


def provenance(step, norm, solver):
    start, _ = prefix(step, solver)
    h = Heads(start, step, norm).run()
    slots = {a: v for (a, size), v in h.slots.items() if size == 8}
    wanted = {
        144: Address("obj", PROJECTED),
        224: 2,
        232: Address("model", OUTPUT_WEIGHTS),
        240: 2 * 2048 * 1024,
    }
    regs = {19: Address("obj"), 20: Address("model", WEIGHTS), 23: 4200, 24: 2}
    if any(slots.get(Address("stack", k)) != v for k, v in wanted.items()) or any(
        h.x[k] != v for k, v in regs.items()
    ):
        raise ValueError("earlier decoder and head paths lost projection provenance")
    # The two copies have destinations above these slots. #106's byte/iteration
    # frame, combined with allocation separation, preserves them through the
    # append. Track all four live nonvolatiles through every cache cut.
    cuts = [
        (BEGIN, {MEMCPY}, []),
        (0xB3EF54, {MEMCPY}, []),
        (GUARD, {CACHE_LOOP}, [False] * 5),
        (CACHE_LOOP, {CACHE_LOOP, DONE}, [False, False, False]),
        (CACHE_LOOP, {CACHE_LOOP, DONE}, [False, False, True]),
        (DONE, {ATTENTION}, [True]),
    ]
    for pc, stops, branches in cuts:
        c = CacheCut(step, pc).go(stops, branches)
        if set(regs) & c.written or c.sp != "sp":
            raise ValueError("cache cut changed a live projection register or stack")
    if 22 not in c.written:
        raise ValueError("attention offset was not set")
    x22 = solve(
        solver,
        CACHE_DECL
        + "\n".join(c.defs)
        + f"(assert (distinct {c.x[22]} {bv(OUT)}))(check-sat)",
    )
    if x22 != ["unsat"]:
        raise ValueError("wrong returned attention offset")
    return h, slots


def trace_output_calls(step, norm, solver):
    h, slots = provenance(step, norm, solver)
    s = Trace()
    s.sp = h.sp
    s.slots = slots
    s.pc = ATTENTION_RETURN
    for k in (19, 20, 23, 24):
        s.regs[k] = h.x[k]
    s.regs[0] = 255
    s.regs[22] = OUT
    groups = output_suffix(step, s, Address("model", WEIGHTS))
    return groups, h, s


def output_suffix(step, s, layer_base):
    """Execute the shared post-attention caller with the actual current layer pointer."""
    s.execute(step, [False], {ENTRY, ENTRY + 4})
    desc = Address("stack", 224)
    expected = [desc, Address("obj", OUT), 2048, Address("obj", PROJECTED), 1024]
    first = {
        "success_edge": both(*s.path),
        "exact_abi": both(*(equal(a, b) for a, b in zip(s.regs, expected))),
        "complete_matrix": both(
            *(
                equal(s.slots[desc.plus(j)], v)
                for j, v in [
                    (0, 2),
                    (8, layer_base.plus(2 * 4195328)),
                    (16, 2 * 2048 * 1024),
                ]
            )
        ),
        "original_bl": str(
            s.calls[-1] == (0xB3F068, ENTRY) and s.regs[30] == PROJECTION_RETURN
        ).lower(),
        "no_write": str(not s.stores and s.reads == [Address("stack", 144)]).lower(),
    }
    if s.pc != ENTRY:
        return {"output_call": first}
    after_return(s, ENTRY)
    s.execute(step, [], {LOOP})
    first["residual_entry"] = both(
        equal(s.regs[8], Address("obj")),
        equal(s.regs[10], 1024),
        equal(s.regs[22], Address("obj", PROJECTED)),
    )
    # The residual loop frame below changes only X8,X10,X22, V0..V3 and
    # flags. The norm setup does not use the values of those modified GPRs.
    s.pc = NORM_SETUP
    for k in (8, 10, 22):
        s.regs[k] = f"x{k}"
    s.stores.clear()
    s.path.clear()
    s.execute(step, [False, True], {NORM, NORM + 4})
    d = Address("stack", 272)
    args = [Address("obj", HIDDEN), 1024, d, Address("obj", 4200), 1024]
    rest = {
        "bf16_nominal_path": both(*s.path),
        "exact_abi": both(*(equal(a, b) for a, b in zip(s.regs, args))),
        "next_scale_slice": both(
            *(
                equal(s.slots[d.plus(j)], v)
                for j, v in [
                    (0, 2),
                    (8, layer_base.plus(2 * 6292736)),
                    (16, 2048),
                ]
            )
        ),
        "original_bl": str(
            s.calls[-1] == (0xB3F180, NORM) and s.regs[30] == NORM_RETURN
        ).lower(),
        "only_descriptor_stores": str(
            Counter(s.stores) == Counter(d.plus(i) for i in (0, 8, 16))
        ).lower(),
    }
    return {"output_call": first, "post_attention_norm": rest}


def post_attention(step, norm, solver):
    groups, _, _ = trace_output_calls(step, norm, solver)
    return groups


class Residual(State):
    """One decoded 8-lane basic block; FP add is the same ARM binary32
    operator as the native matvec. An arbitrary raw memory supplies every lane."""

    def run_group(self, end=NORM_SETUP):
        start = self.pc
        while True:
            pc = self.pc
            if not start <= pc < end or len(self.pcs) >= 20:
                raise ValueError("residual loop escaped")
            self.pcs.append(pc)
            (op,) = struct.unpack_from("<I", self.code, pc - STEP)
            self.pc += 4
            d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
            if op & 0xFFC00000 == 0xACC00000:  # LDP Qt1,Qt2,[Xn],#imm
                r = (op >> 10) & 31
                self.q[d] = self.load(self.x[n], 16)
                self.q[r] = self.load(add(self.x[n], 16), 16)
                self.put(
                    n, add(self.x[n], bv(16 * signed((op >> 15) & 127, 7) % 2**64))
                )
            elif op & 0xFFE00C00 in (0x3CC00000, 0x3C800000):
                a = add(self.x[n], bv(signed((op >> 12) & 511, 9) % 2**64))
                if op & (1 << 22):
                    self.q[d] = self.load(a, 16)
                else:
                    self.store(a, 16, self.q[d])
            elif op & 0xFFE0FC00 == 0x4E20D400:  # FADD Vd.4S,Vn.4S,Vm.4S
                self.q[d] = self.node(
                    pack(
                        [
                            f"(fa {extract(self.q[n], 32 * i, 32)} {extract(self.q[m], 32 * i, 32)})"
                            for i in range(4)
                        ]
                    ),
                    128,
                )
            elif op & 0xFFC00000 in (0x91000000, 0xF1000000):
                k = (op >> 10) & 4095
                if op >> 24 == 0xF1:
                    self.compare(self.x[n], bv(k))
                    self.put(d, f"(bvsub {self.x[n]} {bv(k)})")
                else:
                    self.put(d, add(self.x[n], k))
            elif op & 0xFF000010 == 0x54000000 and (op & 15) == 1:
                dest = pc + 4 * signed((op >> 5) & 0x7FFFF, 19)
                if dest != start or self.pc != end:
                    raise ValueError("residual loop targets")
                return self
            else:
                raise ValueError(f"unsupported residual word {op:#x}")


def residual(step, start=LOOP, end=NORM_SETUP):
    z = Residual(step, start).run_group(end)
    src = "x22"
    dst = add("x8", HIDDEN)

    def lane(j):
        return f"(fa {word_at('mem', add(dst, 4 * j), 4)} {word_at('mem', add(src, 4 * j), 4)})"

    expected = "mem"
    for j in (0, 4):
        expected = write_word(
            expected, add(dst, 4 * j), 16, pack([lane(i) for i in range(j, j + 4)])
        )
    return z, {
        "all_eight_addends_and_stores": eq(z.mem, expected),
        "loads": footprints(
            z.reads, [(src, 16), (add(src, 16), 16), (dst, 16), (add(dst, 16), 16)]
        ),
        "stores": footprints(z.stores, [(dst, 16), (add(dst, 16), 16)]),
        "both_cursors": both(eq(z.x[8], add("x8", 32)), eq(z.x[22], add(src, 32))),
        "rank_and_end": both(
            eq(z.x[10], "(bvsub x10 (_ bv8 64))"), eq(z.zero, eq("x10", bv(8)))
        ),
        "original_sp_and_live": str(z.sp == "sp" and z.written == {8, 10, 22}).lower(),
    }


def discharge(base, defs, goals, solver):
    query = (
        base
        + "\n"
        + "\n".join(defs)
        + "\n(check-sat)\n"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)" for g in goals.values())
    )
    ok, *answers = solve(solver, query)
    if ok != "sat" or len(answers) != len(goals):
        raise ValueError("infeasible or incomplete output projection obligations")
    return dict(zip(goals, answers, strict=True))


def core(step, norm, solver):
    result = {
        k: discharge(declared(), [], g, solver)
        for k, g in post_attention(step, norm, solver).items()
    }
    s, goals = residual(step)
    result["residual_group"] = discharge(MAT_DECL, s.defs, goals, solver)
    return result
