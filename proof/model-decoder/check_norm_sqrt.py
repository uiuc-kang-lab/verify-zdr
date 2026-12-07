"""Validate the integer sqrt helper against the source bit algorithm in local stages."""

from norm_sqrt import Sqrt, SQRT, bv, low, zext
from check_large_zero import solve

FIRST_BIT = 0xB3B9C4
ROUND = 0xB3BB34
PARAMS = "(declare-const input (_ BitVec 32))\n" + "".join(
    f"(declare-const x{i} (_ BitVec 64))\n" for i in range(31)
)


def all_of(values):
    return "(and " + " ".join(values) + ")"


def norm_source(state):
    # The 23 bounded normalize steps and parity adjustment in src/sqrt.rs.
    exp = state.node("(_ BitVec 32)", "(bvlshr input #x00000017)")
    sub = f"(= {exp} #x00000000)"
    m = state.node(
        "(_ BitVec 32)",
        f"(ite {sub} (bvand input #x007fffff) (bvor #x00800000 (bvand input #x007fffff)))",
    )
    e = state.node("(_ BitVec 32)", f"(ite {sub} #xffffff82 (bvsub {exp} #x0000007f))")
    for _ in range(23):
        small = state.node("Bool", f"(bvult {m} #x00800000)")
        m = state.node("(_ BitVec 32)", f"(ite {small} (bvadd {m} {m}) {m})")
        e = state.node("(_ BitVec 32)", f"(ite {small} (bvsub {e} #x00000001) {e})")
    odd = f"(= (bvand {e} #x00000001) #x00000001)"
    m = state.node("(_ BitVec 32)", f"(ite {odd} (bvadd {m} {m}) {m})")
    even = state.node("(_ BitVec 32)", f"(ite {odd} (bvsub {e} #x00000001) {e})")
    n = f"(bvshl {zext(m, 32)} {bv(23)})"
    exponent = f"(bvshl (bvashr {even} #x00000001) #x00000017)"
    return n, exponent, even


def claims(code):
    exports = {}
    seen = set()

    def export(name, state, assumptions, prop):
        seen.update(state.visited)
        exports[name] = (state.defs.copy(), assumptions, prop)

    mag = "(bvand input #x7fffffff)"
    positive = "(and (bvugt input #x00000000) (bvult input #x7f800000))"
    branches_and_returns = (
        ("signed_zero", (True,), f"(= {mag} #x00000000)", "input"),
        (
            "exceptional",
            (False, False),
            f"(or (bvugt {mag} #x7f800000) (bvugt input #x80000000))",
            "#x7fc00000",
        ),
        ("positive_infinity", (False, True, True), "(= input #x7f800000)", "input"),
    )
    input_classes = [g for _, _, g, _ in branches_and_returns] + [positive]
    export("all_input_classes", Sqrt(code, SQRT), "true", "(or " + " ".join(input_classes) + ")")
    for name, branches, guard, value in branches_and_returns:
        state = Sqrt(code, SQRT).run("return", branches)
        export(
            name,
            state,
            "true",
            f"(and (= {all_of(state.guard)} {guard}) (=> {guard} (= {state.s0} {value})))",
        )
    state = Sqrt(code, SQRT).run(FIRST_BIT, (False, True, False))
    export("positive_domain", state, "true", f"(= {all_of(state.guard)} {positive})")
    n, exponent, even = norm_source(state)
    # 2^23 is the first accepted search bit since normalized n is at least 2^46.
    post = all_of(
        [
            f"(= {state.get(8, 32)} {exponent})",
            f"(= {state.get(9, 64)} {n})",
            f"(= {state.get(10, 64)} {bv(1 << 23)})",
            f"(bvule {bv(1 << 46)} {n})",
            f"(bvult {n} {bv(1 << 48)})",
            f"(bvsle {bv(-150, 32)} {even})",
            f"(bvsle {even} {bv(126, 32)})",
        ]
    )
    export("normalized", state, f"(and {positive} (bvuge input #x00800000))", post)
    # Partition all strictly positive subnormals by their leading fraction bit.
    positive_classes = ["(bvuge input #x00800000)"]
    for k in range(23):
        bounds = f"(and (bvuge input {bv(1 << k, 32)}) (bvult input {bv(2 << k, 32)}))"
        positive_classes.append(bounds)
        export(f"subnormal_leading_{k}", state, bounds, post)
    export(
        "positive_classes_exhaustive",
        Sqrt(code, SQRT),
        positive,
        "(or " + " ".join(positive_classes) + ")",
    )
    for i in range(23):
        start = FIRST_BIT + 16 * i
        state = Sqrt(code, start)
        # r is the partial 24-bit root before the next greedy choice.
        r = zext("((_ extract 23 0) x10)", 40)
        state.regs[10] = r
        state.run(start + 16)
        c = f"(bvor {r} {bv(1 << (22 - i))})"
        next_r = f"(ite (bvule (bvmul {c} {c}) x9) {c} {r})"
        bit = 1 << (22 - i)
        aligned = f"(= (bvand {r} {bv(2 * bit - 1)}) {bv(0)})"
        next_shape = f"(=> {aligned} (and (= {c} (bvadd {r} {bv(bit)})) (= (bvand {next_r} {bv(bit - 1)}) {bv(0)})))"
        export(
            f"search_bit_{22 - i}",
            state,
            "true",
            all_of(
                [
                    f"(= {state.regs[10]} {next_r})",
                    f"(bvult {state.regs[10]} {bv(1 << 24)})",
                    f"(= {state.regs[9]} x9)",
                    f"(= {state.regs[8]} x8)",
                    next_shape,
                ]
            ),
        )
    for carry in (True, False):
        state = Sqrt(code, ROUND)
        r = zext("((_ extract 23 0) x10)", 40)
        state.regs[10] = r
        state.run("return", (not carry,))
        # The source uses r*r+r; multiplication distributes over addition in
        # 64-bit words. Use (r+1)*r here and check that identity independently.
        rounded = f"(bvadd {r} (ite (bvugt x9 (bvmul (bvadd {r} {bv(1)}) {r})) {bv(1)} {bv(0)}))"
        exp = f"(bvadd {low('x8', 32)} #x3f800000)"
        actual_carry = f"(= {rounded} {bv(1 << 24)})"
        guard = actual_carry if carry else f"(not {actual_carry})"
        value = (
            f"(bvadd {exp} #x00800000)"
            if carry
            else f"(bvor {exp} (bvand {low(rounded, 32)} #x007fffff))"
        )
        pre = "(= (bvand ((_ extract 31 0) x8) #x007fffff) #x00000000)"
        export(
            "carry_round" if carry else "round",
            state,
            pre,
            f"(and (= {all_of(state.guard)} {guard}) (=> {guard} (= {state.s0} {value})))",
        )
    if seen != set(range(SQRT, SQRT + len(code), 4)):
        raise ValueError("uncovered linked sqrt instructions")
    return exports


def answers(code, solver, selected=None):
    result = {}
    for name, (defs, pre, prop) in claims(code).items():
        if selected is not None and name != selected:
            continue
        query = (
            "(set-logic QF_BV)\n"
            + PARAMS
            + "\n".join(defs)
            + f"\n(assert {pre})\n(assert (not {prop}))\n(check-sat)\n"
        )
        (result[name],) = solve(solver, query)
    return result


def integer_obligations(solver):
    # Arbitrary exact integers. The bit search chooses the lower of two
    # adjacent intervals. At the last bit its interval gives floor(sqrt(n)).
    pre = "(and (>= r 0) (> b 0) (<= (* r r) n) (< n (* (+ r b b) (+ r b b))))"
    mid = "(+ r b)"
    chosen = f"(ite (<= (* {mid} {mid}) n) {mid} r)"
    goals = {
        "search_interval": f"(=> {pre} (and (<= (* {chosen} {chosen}) n) (< n (* (+ {chosen} b) (+ {chosen} b)))))",
        "round_product": "(= (* (+ r 1) r) (+ (* r r) r))",
        "no_search_or_round_wrap": f"(=> (and (<= 0 r) (< r {1 << 24})) (< (* r (+ r 1)) {1 << 48}))",
        "nearest_significand": "(= (> n (+ (* r r) r)) (> (* 4 n) (* (+ (* 2 r) 1) (+ (* 2 r) 1))))",
    }
    for name, g in goals.items():
        q = "(set-logic QF_NIA)\n(declare-const n Int)(declare-const b Int)(declare-const r Int)\n"
        if solve(solver, q + f"(assert (not {g}))(check-sat)") != ["unsat"]:
            raise ValueError("false integer sqrt property " + name)
    return list(goals)


def verify(code, solver, controls):
    import struct

    results = answers(code, solver)
    if set(results.values()) != {"unsat"}:
        raise ValueError(f"false sqrt obligation: {results}")
    # Mutations must produce a genuine bit-vector counterexample in their own
    # basic block. Decoder, timeout, parser and out-of-range errors fail this test.
    cases = [
        ("zero_sign_reversed", 0xB3B7F8, 0x54001B81, "signed_zero"),
        ("nan_payload_not_quiet", 0xB3B80C, 0x52AFF009, "exceptional"),
        ("omit_exponent_bias", 0xB3B9A0, 0x5101F908, "normalized"),
        ("bad_subnormal_shift", 0xB3B83C, 0x1ACA212A, "subnormal_leading_17"),
        ("choose_too_large_root_bit", 0xB3B9D0, 0x9A8B314A, "search_bit_22"),
        ("skip_low_root_bit", 0xB3BB24, 0xB27F014B, "search_bit_0"),
        ("reverse_round_decision", 0xB3BB40, 0x9A8A8549, "round"),
        ("wrong_carry_exponent", 0xB3BB50, 0x52A7F009, "carry_round"),
    ]
    rejected = {}
    if controls:
        for name, pc, word, claim in cases:
            candidate = bytearray(code)
            struct.pack_into("<I", candidate, pc - SQRT, word)
            if answers(candidate, solver, claim) != {claim: "sat"}:
                raise ValueError(f"sqrt mutation {name} survived {claim}")
            rejected[name] = claim
    return {
        "bitvector_queries": results,
        "integer_queries": integer_obligations(solver),
        "distinct_instructions": len(code) // 4,
        "controls": rejected,
    }
