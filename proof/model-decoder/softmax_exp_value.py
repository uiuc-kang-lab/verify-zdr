"""Link the inlined scalar exponential to the source's range reduction and Horner recurrence."""

from softmax_scalar import COEFFICIENTS, SIGN, at, coefficients, f32, require


# These term normalizations use the checked binary32 laws in softmax_fp_laws.
# No reassociation, distribution, cancellation, folding x*0 or contraction is allowed.
def const(bits):
    return ("neg", ("bits", bits ^ SIGN)) if bits & SIGN else ("bits", bits)


def neg(x):
    return x[1] if x[0] == "neg" else ("neg", x)


def ordered(op, a, b):
    return (op, *sorted((a, b), key=repr))


def mul(a, b):
    if a[0] == "neg":
        return neg(mul(a[1], b))
    if b[0] == "neg":
        return neg(mul(a, b[1]))
    return ordered("mul", a, b)


def add(a, b):
    if a == b:
        return mul(a, const(f32(2.0)))
    return ordered("add", a, b)


def block(code, start, words, label):
    require([at(code, start + 4 * i) for i in range(len(words))] == words, "wrong " + label)


def branches(code):
    # Compare the magnitude to infinity before FCMP. B.MI is an ordered
    # less-than. B.LE after the second comparison is reached only for non-NaNs.
    block(code, 0xB3B0B4, [0x52AFF80A, 0x1E270143], "NaN constant")
    block(
        code,
        0xB3B0D4,
        [
            0x1E26004A,
            0x1200794A,
            0x6B0D015F,
            0x54FFFEA8,
            0x2F00E403,
            0x1E282040,
            0x54FFFE84,
            0x1E292040,
            0x5400006D,
            0x52AFF00A,
            0x17FFFFEF,
        ],
        "exponential classification",
    )
    block(code, 0xB3B1E0, [0x52AFF00D, 0x17FFFFB6], "classification state for the next numerator")


def floating_instruction(ins, regs):
    d, n, m = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31
    action = {0x1E200800: mul, 0x1E202800: add}.get(ins & 0xFFE0FC00)
    require(action is not None, "unexpected FP coefficient or arithmetic operation")
    regs[d] = action(regs[n], regs[m])


def reduction(code):
    simd, slots = coefficients(code)
    branches(code)
    # Restore the source of each FP input to FCVTZS. The sign-mask BSL takes
    # the sign bit of x and the 31 low bits of 0.5. The separate range query
    # justifies conversion for every x reaching this block.
    block(
        code,
        0xB3B100,
        [0x1E2C1005, 0x6F046403, 0xBD4037E4, 0x128012AD, 0x5280100E],
        "rounding constants",
    )
    arg = ("x",)
    half = ("signed_half", arg)
    regs = {i: const(v) for i, v in simd.items()}
    regs.update({2: arg, 5: const(f32(0.5)), 4: const(slots[52])})
    floating_instruction(at(code, 0xB3B114), regs)
    require(at(code, 0xB3B118) == 0x6E621CA3, "wrong rounding half sign")
    regs[3] = half
    floating_instruction(at(code, 0xB3B11C), regs)
    require(
        regs[3] == add(mul(arg, const(f32(1.4426950408889634))), half), "wrong exponent argument"
    )
    block(
        code,
        0xB3B120,
        [
            0xBD4033E4,
            0x1E38006A,
            0x3102595F,
            0x1A8DC14D,
            0x710201BF,
            0x1A8EB1AD,
            0x7101FD5F,
            0x1E2201A3,
        ],
        "exponent conversion and clamp",
    )
    # exp_integer_goals checks the interpreted CSEL value for every int32 raw
    # exponent before this substitution. SCVTF of the two equal integers is identical.
    n = ("f32_of_clamped_integer",)
    regs[3], regs[4] = n, const(slots[48])
    for pc in (0xB3B140, 0xB3B144, 0xB3B148):
        floating_instruction(at(code, pc), regs)
    require(at(code, 0xB3B14C) == 0x1E2E1004, "wrong polynomial one")
    regs[4] = const(f32(1.0))
    floating_instruction(at(code, 0xB3B150), regs)
    ref = add(
        add(arg, neg(mul(n, const(f32(0.693145751953125))))),
        neg(mul(n, const(f32(0.000001428606765330187)))),
    )
    require(regs[2] == ref, "range remainder differs")
    require(at(code, 0xB3B154) == 0x2F00E403, "wrong Horner initial zero")
    regs[3] = const(0)
    horner = const(0)
    for coefficient in COEFFICIENTS:
        horner = add(mul(horner, ref), const(f32(coefficient)))
    for pc in range(0xB3B158, 0xB3B198, 4):
        floating_instruction(at(code, pc), regs)
    require(regs[2] == horner, "Horner coefficients, order or operation differ")
    return regs


def scaling(code):
    # The two CMPs use raw W10. The shift and additions use clamped W13.
    # The exact branch decisions and int32 encodings are checked by the BV goals.
    block(code, 0xB3B198, [0x540000AD, 0x0F0367E3], "high exponent branch")
    block(
        code,
        0xB3B1A8,
        [
            0x1400000E,
            0x530921AD,
            0x3101F95F,
            0x540000EA,
            0x52AFD00A,
            0x0B0A01AA,
            0x1E270143,
            0x52A0100A,
        ],
        "small exponent branch and constants",
    )
    block(code, 0xB3B1CC, [0x14000003, 0x52A7F00A, 0x0B0A01AA, 0x1E270143], "normal power bits")
    y = ("horner",)
    high = const(0x7F000000)
    least = const(0x00800000)
    mid = ("power_n",)
    sub = ("power_n_plus_126",)
    hi_regs = {2: y, 3: high}
    for pc in (0xB3B1A0, 0xB3B1A4):
        floating_instruction(at(code, pc), hi_regs)
    require(hi_regs[3] == mul(mul(y, high), const(f32(2.0))), "high exponent scaling differs")
    small_regs = {2: y, 3: sub}
    floating_instruction(at(code, 0xB3B1C8), small_regs)
    small_regs[3] = least
    floating_instruction(at(code, 0xB3B1DC), small_regs)
    mid_regs = {2: y, 3: mid}
    floating_instruction(at(code, 0xB3B1DC), mid_regs)
    require(
        small_regs[3] == mul(mul(y, sub), least) and mid_regs[3] == mul(y, mid),
        "power scaling differs",
    )


def exp_integer_goals():
    pre = """(set-logic QF_BV)
(declare-const raw (_ BitVec 32))
(define-fun at_least_low () (_ BitVec 32) (ite (bvsgt raw #xffffff6a) raw #xffffff6a))
(define-fun native_n () (_ BitVec 32) (ite (bvslt at_least_low #x00000080) at_least_low #x00000080))
(define-fun n () (_ BitVec 32) (ite (bvslt raw #xffffff6a) #xffffff6a (ite (bvsgt raw #x00000080) #x00000080 raw)))
(define-fun shifted () (_ BitVec 32) (bvshl native_n #x00000017))
(define-fun power ((i (_ BitVec 32))) (_ BitVec 32) (bvshl (bvadd i #x0000007f) #x00000017))
"""
    goals = {
        "integer_clamp": "(= native_n n)",
        "high_decision": "(= (bvsgt raw #x0000007f) (bvsgt n #x0000007f))",
        "small_decision": "(= (bvslt raw #xffffff82) (bvslt n #xffffff82))",
        "normal_bits": "(= (bvadd shifted #x3f800000) (power n))",
        "small_bits": "(= (bvadd shifted #x7e800000) (power (bvadd n #x0000007e)))",
        "small_final_factor": "(= #x00800000 (power #xffffff82))",
        "high_factor": "(= #x7f000000 (power #x0000007f))",
        "signed_half": "(= (bvor (bvand #x80000000 raw) #x3f000000) (ite (bvslt raw #x00000000) #xbf000000 #x3f000000))",
    }
    return pre, goals
