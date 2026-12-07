"""Rank, load/store frame and normal return for the linked mixed SIMD/scalar loop."""

from output_projection import discharge
from silu_lane import (
    BASE,
    EPILOGUE,
    SCALAR,
    STEP,
    STORE,
    VECTOR,
    block,
    check,
    instruction,
    load_constants,
)
from transition import signed


def stack(code):
    # Spill slots hold original register identities. The loop changes GPRs
    # X8..X15 and FP scratch, including D8..D15, and leaves SP and LR live.
    original = {("x", i): ("x", i) for i in range(31)}
    original.update({("d", i): ("d", i) for i in range(32)})
    reg = original.copy()
    mem = {}
    sp = 0
    pcs = [*range(BASE, BASE + 20, 4), *range(EPILOGUE, EPILOGUE + 20, 4)]
    for pc in pcs:
        w = instruction(code, pc)
        rd = w & 31
        rn = (w >> 5) & 31
        rr = (w >> 10) & 31
        top = w & 0xFE000000
        check(
            top in (0x6C000000, 0xA8000000) and rn == 31, "wrong SiLU callee-save pair"
        )
        kind = "d" if top == 0x6C000000 else "x"
        mode = (w >> 23) & 3
        off = signed((w >> 15) & 127, 7) * 8
        check(mode in (1, 2, 3), "wrong SiLU spill mode")
        addr = sp + (0 if mode == 1 else off)
        for j, r in enumerate((rd, rr)):
            k = addr + 8 * j
            check(-80 <= k <= -8, "SiLU spill escaped its frame")
            if pc < EPILOGUE:
                check(not w & (1 << 22) and k not in mem, "wrong SiLU spill")
                mem[k] = reg[kind, r]
            else:
                check(w & (1 << 22), "wrong SiLU restore")
                reg[kind, r] = mem[k]
        if mode != 2:
            sp += off
        if pc == BASE + 16:
            check(
                sp == -80 and set(mem) == set(range(-80, 0, 8)), "incomplete SiLU frame"
            )
            reg["x", 29] = ("frame",)
            for i in range(8, 16):
                reg["d", i] = ("clobber", i)
    block(code, BASE + 20, [0x910103FD], "wrong SiLU frame pointer")
    block(code, EPILOGUE + 20, [0xD65F03C0], "wrong SiLU original return")
    check(sp == 0 and reg == original, "SiLU nonvolatile frame not restored")


def loops(code, solver):
    stack(code)
    block(
        code,
        BASE + 24,
        [
            0xB4001E41,
            0xD1000428,
            0xEB08007F,
            0x9A883068,
            0xF1000D1F,
            0x54000068,
            0xAA1F03E8,
            0x14000078,
        ],
        "wrong SiLU size partition",
    )
    for pc, w in [
        (0xB3AA10, 0x91000508),
        (0xB3AA14, 0x52800089),
        (0xB3AA28, 0xF240050A),
        (0xB3AA30, 0x9A8A0129),
        (0xB3AAD4, 0xCB090108),
        (0xB3AAD8, 0xAA0003E9),
        (0xB3AADC, 0xAA0203EA),
        (0xB3AAE0, 0xAA0803EB),
        (VECTOR, 0x3DC00128),
        (VECTOR + 8, 0xF100116B),
        (0xB3ABD0, 0x3CC10546),
        (0xB3ABE0, 0x3C810524),
        (0xB3ABE4, 0x54FFF801),
    ]:
        block(code, pc, [w], "wrong SiLU vector count, backedge or data access")
    # All other SIMD setup registers X10/W10 and X11/W11 are dead by the
    # three MOVs above. X8 and X9 must survive the constant materialization.
    for pc in range(0xB3AA0C, VECTOR, 4):
        w = instruction(code, pc)
        if w & 0xFF800000 in (0x52800000, 0x72800000, 0x12800000):
            check(
                w & 31 in (10, 11) or pc == 0xB3AA14,
                "SiLU setup corrupted live pointer/count",
            )
    for pc in range(SCALAR, STEP, 4):
        w = instruction(code, pc)
        if w & 0xFF800000 in (0x52800000, 0x72800000, 0x12800000):
            check(w & 31 in range(9, 14), "SiLU scalar setup corrupted a loop pointer")
    # Every path in scalar_lane visits STEP (gate load) and its common tail
    # (up load and gate store). Its internal FP paths only use W14/15.
    block(
        code,
        STORE,
        [
            0xEB08007F,
            0x540001E0,
            0x1E202B39,
            0x1E391B18,
            0xBC687859,
            0x1E390B18,
            0xBC287818,
            0x91000508,
            0xEB08003F,
            0x54FFF701,
        ],
        "wrong scalar cleanup memory/branch",
    )
    load_constants(code, True)
    load_constants(code, False)
    d = """(set-logic QF_LIA)
(declare-const n Int)(declare-const j Int)(declare-const t Int)(declare-const i Int)
(declare-const gate Int)(declare-const up Int)(declare-const sp Int)
(define-fun sep ((a Int)(b Int)(c Int)(d Int)) Bool (or (<= (+ a b) c) (<= (+ c d) a)))
(define-fun ok ((a Int)(b Int)) Bool (and (<= 0 a) (< (+ a b) 18446744073709551616)))
(assert (and (>= n 8) (= (mod n 4) 0) (< n 4611686018427387904) (<= 0 i) (< i n)
 (ok gate (* 4 n)) (ok up (* 4 n)) (ok (- sp 80) 80) (= (mod sp 16) 0)
 (sep gate (* 4 n) up (* 4 n)) (sep gate (* 4 n) (- sp 80) 80) (sep up (* 4 n) (- sp 80) 80)))
(define-fun m () Int (- n 4))(define-fun groups () Int (div m 4))
(assert (and (<= 0 j) (< j groups) (<= m t) (< t n)))
"""
    g = {
        "setup_select": "(and (> (ite (< n (- n 1)) n (- n 1)) 3) (= (+ (- n 1) 1) n) (= (- n (ite (= (mod n 4) 0) 4 (mod n 4))) m))",
        "native_length": "(=> (= n 3072) (and (= m 3068) (= groups 767)))",
        "simd_iteration_range": "(and (<= 0 (* 4 j)) (<= (+ (* 4 j) 4) m) (= (= (- m (* 4 j) 4) 0) (= (+ j 1) groups)))",
        "simd_loads_stores": "(and (ok (+ gate (* 16 j)) 16) (ok (+ up (* 16 j)) 16) (sep (+ gate (* 16 j)) 16 up (* 4 n)) (sep (+ gate (* 16 j)) 16 (- sp 80) 80))",
        "simd_prefix": "(and (= (< i (* 4 (+ j 1))) (or (< i (* 4 j)) (and (<= (* 4 j) i) (< i (+ (* 4 j) 4))))) (= (* 4 groups) m))",
        "scalar_reads_bounds": "(and (distinct t n) (ok (+ up (* 4 t)) 4) (ok (+ gate (* 4 t)) 4) (sep (+ gate (* 4 t)) 4 up (* 4 n)))",
        "scalar_prefix": "(and (= (< i (+ t 1)) (or (< i t) (= i t))) (= (= (+ t 1) n) (= t (- n 1))) (= (- n m) 4))",
        "whole_call": "(and (< i n) (not (< i 0)) (or (< i m) (and (<= m i) (< i (+ m 4)))))",
    }
    ans = discharge(d, [], g, solver)
    check(set(ans.values()) == {"unsat"}, "invalid SiLU loop rank/frame")
    return ans
