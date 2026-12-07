"""Join the first normalized layer-zero activation to all three actual calls."""

from check_large_zero import solve
from check_norm_call import LAYER_END, WEIGHTS, WIDTH, declared
from norm_call_path import Address, EMBED, NORM, Trace, equal
from matvec_machine import ENTRY

# Name, first weight element within layer, number of output rows, destination.
PROJECTIONS = (
    ("query", 1024, 2048, 8296, 0xB3E418),
    ("key", 2098176, 1024, 16488, 0xB3E450),
    ("value", 3146752, 1024, 20584, 0xB3E480),
)


def after_return(s, callee):
    if s.pc != callee:
        raise ValueError(f"incorrect callee {s.pc:#x}")
    s.pc = s.regs[30]
    # #99 and the current matvec proofs restore the caller's callee-saved GPRs,
    # SP and original LR. The caller can rely on no initial X0--X18 or flags.
    s.regs[:19] = [f"after_x{i}" for i in range(19)]
    s.carry, s.zero = "after_cf", "after_zf"
    s.reads.clear()
    s.stores.clear()
    s.pcs.clear()


def caller(source, solver, only=None):
    s = Trace()
    s.execute(source, [True, False, False, False, True, False], {EMBED})
    s.embedding_return()
    s.execute(source, [False, True, False], {NORM})
    callee = NORM
    rows = {}
    for name, offset, count, dst, bl in PROJECTIONS:
        after_return(s, callee)
        s.execute(source, [], {ENTRY, ENTRY + 4})
        descriptor = Address("stack", 272)
        expected = [descriptor, Address("obj", 4200), WIDTH, Address("obj", dst), count]
        props = {
            "actual_bl_and_link": equal(s.regs[30], bl + 4)
            if s.calls[-1] == (bl, ENTRY)
            else "false",
            "complete_call_abi": "(and "
            + " ".join(equal(a, b) for a, b in zip(s.regs, expected))
            + ")",
            "bf16_tag": equal(s.slots[descriptor], 2),
            "packed_slice": equal(
                s.slots[descriptor.plus(8)], Address("model", WEIGHTS + 2 * offset)
            ),
            "all_matrix_bytes": equal(s.slots[descriptor.plus(16)], 2 * WIDTH * count),
            "only_descriptor_writes": str(
                sorted(a.offset for a in s.stores if a.region == "stack") == [272, 280, 288]
                and len(s.stores) == 3
                and not s.reads
            ).lower(),
            "stack_restored": equal(s.sp, Address("stack")),
            "inside_guarded_first_layer": str(
                0 <= 2 * offset and WEIGHTS + 2 * offset + 2 * count * WIDTH <= LAYER_END
            ).lower(),
        }
        if only is None or only[0] == name:
            if only:
                props = {only[1]: props[only[1]]}
            qs = "".join(f"(push)(assert (not {term}))(check-sat)(pop)" for term in props.values())
            rows[name] = dict(zip(props, solve(solver, declared() + qs), strict=True))
        if s.pc != ENTRY:
            break
        callee = ENTRY
    return rows


def buffers(solver):
    # All buffer offsets are relative to the same constructed Decoder. The
    # caller's descriptor and both callee spill frames occupy separate ranges.
    d = """(set-logic QF_LIA)
(declare-const obj Int)(declare-const stack Int)(declare-const model Int)
(define-fun sep ((p Int)(n Int)(q Int)(m Int)) Bool (or (<= (+ p n) q) (<= (+ q m) p)))
(define-fun extent ((p Int)(n Int)) Bool (and (<= 0 p) (< (+ p n) 18446744073709551616)))
(assert (and (extent obj 69736) (extent (- stack 64) 8640) (extent model 1192099840)
             (sep obj 69736 (- stack 64) 8640) (sep obj 69736 model 1192099840)
             (sep (- stack 64) 8640 model 1192099840) (= (mod stack 16) 0)))
"""
    props = {}
    for name, start, count, dst, _ in PROJECTIONS:
        out = f"(+ obj {dst})"
        size = 4 * count
        weights = f"(+ model {WEIGHTS + 2 * start})"
        n = 2 * WIDTH * count
        props[name + "_call_geometry"] = (
            f"(and (extent {out} {size}) (extent {weights} {n}) (sep {out} {size} (+ obj 4200) 4096) (sep {out} {size} {weights} {n}) (sep {out} {size} (- stack 16) 16) (sep (- stack 16) 16 {weights} {n}) (sep (- stack 16) 16 (+ obj 4200) 4096) (sep (- stack 16) 16 (+ stack 272) 24) (sep {out} {size} (+ stack 272) 24))"
        )
    for i, (first, _, n, a, _) in enumerate(PROJECTIONS):
        for second, _, m, b, _ in PROJECTIONS[i + 1 :]:
            props[first + "_" + second + "_disjoint"] = (
                f"(sep (+ obj {a}) {4 * n} (+ obj {b}) {4 * m})"
            )
    feasible, *ans = solve(
        solver,
        d
        + "(check-sat)"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)" for g in props.values()),
    )
    if feasible != "sat" or ans != ["unsat"] * len(props):
        raise ValueError("Q/K/V buffer geometry failure")
    return list(props)
