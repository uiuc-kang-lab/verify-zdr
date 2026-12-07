"""Native softmax control and memory frame for 1..2048 binary32 scores."""

import struct

from attention_path import SOFTMAX, VALUES, Path, Ptr, binary, plus, same, word
from transition import bv, signed

MAX = 0xB3B08C
EXP_INIT = 0xB3B0A0
EXP_ENTRY = 0xB3B0CC
EXP_STORE = 0xB3B0BC
DIV_INIT = 0xB3B1E8
VEC = 0xB3B204
VEC_END = 0xB3B220
SCALAR = 0xB3B230
ONE = 0xB3B23C


class Frame(Path):
    """Forget FP results while tracking their effects on pointers and exception-free control."""

    def __init__(self, code, pc):
        super().__init__(code, pc)
        self.accesses = []

    def vector(self, a, reg, lanes, load):
        self.accesses.append(("load" if load else "store", a, 4 * lanes))

    def extra(self, op, d, n, m, base):
        if op & 0xFFE00C00 in (0xBC400400, 0xBC000400):
            self.vector(base, d, 1, bool(op & (1 << 22)))
            self.x[n] = plus(base, signed((op >> 12) & 511, 9))
        elif op & 0xFFC00000 == 0xBD400000:
            self.vector(plus(base, 4 * ((op >> 10) & 4095)), d, 1, True)
        elif op & 0xFFE0FC00 in (0x1E202000, 0x1E204C00, 0x4E000400, 0x6E20FC00):
            # FCMP changes flags; FCSEL/DUP/FDIV only write their FP destination.
            if op & 0xFFE0FC00 == 0x1E202000:
                self.nz = {}
            else:
                self.q[d] = [0] * 4
        else:
            return False
        return True


def exp_paths(code):
    """Enumerate all data-dependent branches of the inlined exp trip.

    Explore both outcomes of comparisons, including infeasible ones. Every
    path must reach the common sum/store without a call, store or counter write.
    """
    finished = []
    pending = [(EXP_ENTRY, (), (), frozenset(), frozenset())]
    while pending:
        pc, path, reads, gpr, simd = pending.pop()
        if pc == EXP_STORE:
            finished.append((path, reads, gpr, simd))
            continue
        if pc in path or not 0xB3B0B4 <= pc < DIV_INIT or pc % 4:
            raise ValueError("unbounded exp trip or unexpected transfer")
        (op,) = struct.unpack_from("<I", code, pc - 0xB3ADE0)
        d, n = op & 31, (op >> 5) & 31
        path = path + (pc,)
        if op >> 26 == 5:
            succ = [pc + 4 * signed(op & 0x3FFFFFF, 26)]
        elif op & 0xFF000010 == 0x54000000:
            succ = [pc + 4, pc + 4 * signed((op >> 5) & 0x7FFFF, 19)]
        else:
            succ = [pc + 4]
            if op & 0xFFC00000 == 0xBD400000:  # LDR St,[Xn,#scaled imm]
                reads += ((n, 4 * ((op >> 10) & 4095)),)
                simd |= {d}
            elif (
                op & 0xFFFFFC00 in (0x1E260000, 0x1E380000)
                or op & 0xFF800000 in (0x12000000, 0x12800000, 0x52800000, 0x53000000)
                or op & 0xFFE0FC00 in (0x0B000000, 0x1A800000, 0x1A80C000, 0x1A80B000)
            ):
                gpr |= {d}
            elif op & 0x7F200000 == 0x6B000000 or op & 0x7F000000 in (0x31000000, 0x71000000):
                if d != 31:
                    raise ValueError("unexpected flag-setting destination")
            elif op & 0xFFE0FC00 == 0x1E202000:
                pass  # FCMP
            elif (
                op & 0xFFFFFC00 in (0x1E220000, 0x1E270000)
                or op & 0xFFE0FC00
                in (0x1E200800, 0x1E202800, 0x1E203800, 0x1E220000, 0x1E270000, 0x6E601C00)
                or op & ~((255 << 13) | 31) == 0x1E201000
                or op & ~31 in (0x2F00E400, 0x6F046400, 0x0F0367E0)
            ):
                simd |= {d}
            else:
                raise ValueError(f"unknown exp footprint {op:08x} at {pc:#x}")
        for next_pc in succ:
            pending.append((next_pc, path, reads, gpr, simd))
    if not finished or any(
        not g <= {10, 13, 14}
        or not q <= {2, 3, 4, 5}
        or not r
        or r[0] != (8, 0)
        or not set(r[1:]) <= {(31, 48), (31, 52)}
        for _, r, g, q in finished
    ):
        raise ValueError("exponential trip changes its frame or reads outside the current input")
    return {
        "acyclic_paths": len(finished),
        "longest_trip_instructions": max(len(a[0]) for a in finished),
        "exp_gpr_scratch": sorted(set().union(*(r[2] for r in finished))),
        "exp_fp_scratch": sorted(set().union(*(r[3] for r in finished))),
    }


def frame_cuts(code):
    """Boolean SMT equations for the loop ranks, visited indices and writes."""
    out = {}
    n = plus("pos", 1)
    n8 = binary("bvand", n, 2**64 - 8)
    declare = {2: "pos", 5: Ptr("work"), 16: n}

    def new(pc):
        s = Frame(code, pc)
        s.sp = Ptr("stack")
        for k, v in declare.items():
            s.x[k] = v
        s.cells["stack", 16, 8] = n8
        s.cells["stack", 24, 8] = n
        return s

    def check(name, s, guard, goal, reads):
        if len(s.accesses) != len(reads):
            raise ValueError("unexpected softmax memory access count " + name)
        expect = ["(= " + allof(s.guard) + " " + guard + ")", *goal]
        for (kind, a, size), (want, b, num) in zip(s.accesses, reads):
            expect += [same(a, b), str(kind == want and size == num).lower()]
        # All GPRs outside these four + scratch across exp, all stack cells and
        # all memory outside the explicit score stores have their old values.
        ok = (
            all(s.x[i] == declare.get(i, f"x{i}") for i in range(31) if i not in (8, 9, 10, 13, 14))
            and s.sp == Ptr("stack")
            and not s.stores
            and all(
                s.q[i] == [s.t.make("initial_simd", i, j) for j in range(4)] for i in range(8, 32)
            )
        )
        expect.append(str(ok).lower())
        out[name] = allof(expect)

    def allof(xs):
        return "(and " + " ".join(xs) + ")" if xs else "true"

    s = new(SOFTMAX).step({MAX})
    check("maximum_init", s, "true", [same(s.x[8], Ptr("work")), same(s.x[9], n)], [])
    here = Ptr("work", mul4("t"))
    left = binary("bvsub", n, "t")
    for go in (False, True):
        s = new(MAX)
        s.x[8], s.x[9] = here, left
        s.step({MAX, EXP_INIT}, [go])
        check(
            "maximum_repeat" if go else "maximum_done",
            s,
            "(distinct t pos)" if go else "(= t pos)",
            [same(s.x[8], plus(here, 4)), same(s.x[9], binary("bvsub", left, 1))],
            [("load", here, 4)],
        )
        s = new(EXP_STORE)
        s.x[8], s.x[9] = here, left
        s.step({DIV_INIT, EXP_ENTRY}, [not go])
        check(
            "exp_repeat" if go else "exp_done",
            s,
            "(distinct t pos)" if go else "(= t pos)",
            [same(s.x[8], plus(here, 4)), same(s.x[9], binary("bvsub", left, 1))],
            [("store", here, 4)],
        )
    s = new(EXP_INIT).step({EXP_ENTRY})
    check("exp_init", s, "true", [same(s.x[8], Ptr("work")), same(s.x[9], n)], [])
    for vector in (False, True):
        s = new(DIV_INIT).step({VEC, SCALAR}, [vector])
        guard = f"(bvuge {word(n)} {bv(8)})"
        check(
            "div_vector_init" if vector else "div_short_init",
            s,
            guard if vector else f"(not {guard})",
            [same(s.x[9], n8 if vector else 0)]
            + ([same(s.x[8], Ptr("work", 16))] if vector else []),
            [],
        )
    for go in (False, True):
        s = new(VEC)
        first = binary("bvshl", "t", 3)
        at = Ptr("work", mul4(first))
        left = binary("bvsub", n8, first)
        s.x[8], s.x[9] = plus(at, 16), left
        s.step({VEC, VEC_END}, [go])
        check(
            "divide_eight_repeat" if go else "divide_eight_end",
            s,
            f"(distinct {word(left)} {bv(8)})" if go else same(left, 8),
            [same(s.x[8], plus(at, 48)), same(s.x[9], binary("bvsub", left, 8))],
            [(kind, plus(at, i), 16) for kind in ("load", "store") for i in (0, 16)],
        )
        s = new(VEC_END).step({VALUES, SCALAR}, [not go])
        check(
            "div_has_tail" if go else "div_no_tail",
            s,
            f"(distinct {word(n)} {word(n8)})" if go else same(n, n8),
            [same(s.x[9], n8)],
            [],
        )
    for go in (False, True):
        s = new(ONE)
        s.x[8], s.x[9] = here, binary("bvsub", n, "t")
        s.step({ONE, VALUES}, [go])
        check(
            "div_scalar_repeat" if go else "div_scalar_end",
            s,
            "(distinct t pos)" if go else "(= t pos)",
            [
                same(s.x[8], plus(here, 4)),
                same(s.x[9], binary("bvsub", binary("bvsub", n, "t"), 1)),
            ],
            [("load", here, 4), ("store", here, 4)],
        )
    s = new(SCALAR)
    s.x[9] = n8
    s.step({ONE})
    check(
        "div_scalar_init",
        s,
        "true",
        [same(s.x[8], Ptr("work", mul4(n8))), same(s.x[9], binary("bvsub", n, n8))],
        [],
    )
    return out


def mul4(x):
    return binary("bvshl", x, 2)
