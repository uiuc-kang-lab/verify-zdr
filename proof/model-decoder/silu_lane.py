"""Symbolically execute one lane of the linked NEON and scalar SiLU paths.

Expressions represent canonical binary32 values. softmax_exp_value supplies
the checked commutativity, negation and doubling rewrites. Integer masks/data
are kept as bit patterns through every select, clamp and exponent scale.
"""

import struct

from norm_reference import op as constant_op
from softmax_exp_value import add, const, mul, neg
from softmax_scalar import COEFFICIENTS, f32

BASE, VECTOR, SCALAR, STEP, STORE, EPILOGUE = (
    0xB3A9D4,
    0xB3AAE4,
    0xB3ABE8,
    0xB3AC90,
    0xB3AD8C,
    0xB3ADB4,
)
MASK = 0xFFFFFFFF
ARG, UP, N, RAW = ("gate",), ("up",), ("float_clamped",), ("raw_exponent",)
HALF, ONE, INF, NAN = 0x3F000000, 0x3F800000, 0x7F800000, 0x7FC00000


def instruction(code, pc):
    return struct.unpack_from("<I", code, pc - BASE)[0]


def check(b, reason):
    if not b:
        raise ValueError(reason)


def block(code, pc, words, reason):
    check([instruction(code, pc + 4 * i) for i in range(len(words))] == words, reason)


def floating(x):
    return const(x) if isinstance(x, int) else x


def fop(name, a, b):
    if isinstance(a, int) and isinstance(b, int):
        return constant_op(name, a, b, False)
    a, b = floating(a), floating(b)
    if name == "sub":
        return add(a, neg(b))
    if name == "div":
        return ("div", a, b)
    return {"add": add, "mul": mul}[name](a, b)


def fneg(x):
    return x ^ 0x80000000 if isinstance(x, int) else neg(x)


def blend(mask, yes, no):
    if mask == MASK:
        return yes
    if mask == 0:
        return no
    if mask == 0x7FFFFFFF and yes == HALF and no == neg(ARG):
        return ("signed_half", neg(ARG))
    raise ValueError("unexpected SiLU lane mask or sign")


def load_constants(code, vector):
    # The non-constant setup instructions are the decoded count/pointer setup
    # checked by silu_control. SIMD immediates below denote their low 32 bits.
    regs = {}
    q = {}
    first, last = (0xB3AA0C, VECTOR) if vector else (SCALAR, STEP)
    indices = {0xB3AA10, 0xB3AA28, 0xB3AA30, 0xB3AAD4, 0xB3AAD8, 0xB3AADC, 0xB3AAE0}
    imm = {
        0x6F03D7E0: 0xFF800000,
        0x6F01D7E0: 0xFFC00000,
        0x4F0167E0: HALF,
        0x6F00E400: 0,
        0x4F03F600: ONE,
        0x4F0307E0: 127,
        0x4F044400: 0x00800000,
        0x4F0367E0: 0x7F000000,
        0x6F0307C0: 0xFFFFFF81,
        0x2F00E400: 0,
        0x0F0367E0: 0x7F000000,
        0x1E2E1000: ONE,
        0x1E2C1000: HALF,
        0x6F046400: 0x7FFFFFFF,
    }
    for pc in range(first, last, 4):
        w = instruction(code, pc)
        d = w & 31
        n = (w >> 5) & 31
        if pc in indices:
            continue
        if w & 0xFF800000 in (0x52800000, 0x72800000, 0x12800000):
            shift = ((w >> 21) & 1) * 16
            k = ((w >> 5) & 65535) << shift
            regs[d] = (
                regs[d] & ~(65535 << shift) | k
                if w >> 24 == 0x72
                else ~k
                if w >> 24 == 0x12
                else k
            ) & MASK
        elif w & 0xFFFFFC00 in (0x4E040C00, 0x1E270000):
            q[d] = regs[n]
        elif w & ~31 in imm:
            q[d] = imm[w & ~31]
        elif w & 0xFFFFFC00 == 0x6EA0F800:
            q[d] = fneg(q[n])
        else:
            raise ValueError(f"unrecognized SiLU constant setup {w:#x}")
    return regs, q


def exponent_argument():
    return fop(
        "add", fop("mul", neg(ARG), f32(1.4426950408889634)), ("signed_half", neg(ARG))
    )


def source_den(region, scale):
    if region == "nan":
        return NAN
    if region == "positive_saturation":
        return ONE
    if region == "negative_saturation":
        return INF
    remainder = fop(
        "sub",
        fop("sub", neg(ARG), fop("mul", N, f32(0.693145751953125))),
        fop("mul", N, f32(0.000001428606765330187)),
    )
    y = 0
    for k in COEFFICIENTS:
        y = fop("add", fop("mul", y, remainder), f32(k))
    if scale == "high":
        y = fop("mul", fop("mul", y, 0x7F000000), f32(2))
    elif scale == "low":
        y = fop("mul", fop("mul", y, ("power_n_plus_126",)), 0x00800000)
    else:
        y = fop("mul", y, ("power_n",))
    return fop("add", ONE, y)


def vector_lane(code, region, scale):
    _, q = load_constants(code, True)
    constant_bank = q.copy()
    for pc in range(VECTOR, 0xB3ABE0, 4):
        w = instruction(code, pc)
        d = w & 31
        n = (w >> 5) & 31
        m = (w >> 16) & 31
        a, b = q.get(n), q.get(m)
        tag = w & 0xFFE0FC00
        if w == 0x3DC00128:
            q[d] = ARG
        elif w == 0x3CC10546:
            q[d] = UP
        elif w == 0xF100116B:
            continue
        elif w & ~31 in (0x6F046400, 0x6F0406A0, 0x4F040400):
            q[d] = {0x6F046400: 0x7FFFFFFF, 0x6F0406A0: (-150) & MASK, 0x4F040400: 128}[
                w & ~31
            ]
        elif tag in (0x6E20DC00, 0x4E20D400, 0x4EA0D400, 0x6E20FC00):
            q[d] = fop(
                {
                    0x6E20DC00: "mul",
                    0x4E20D400: "add",
                    0x4EA0D400: "sub",
                    0x6E20FC00: "div",
                }[tag],
                a,
                b,
            )
        elif w & 0xFFFFFC00 == 0x6EA0F800:
            q[d] = fneg(a)
        elif w & 0xFFFFFC00 == 0x4EA0F800:
            check(a == ARG, "wrong SiLU magnitude input")
            q[d] = ("magnitude",)
        elif tag == 0x6EA0E400:
            if (a, b) == (ARG, f32(103.97208404541016)):
                want = region == "positive_saturation"
            elif (a, b) == (f32(-88.72283935546875), ARG):
                want = region == "negative_saturation"
            else:
                raise ValueError("wrong SiLU saturation compare")
            q[d] = MASK if want else 0
        elif tag == 0x6EA03400:
            check((a, b) == (INF + 1, ("magnitude",)), "wrong SiLU NaN test")
            q[d] = 0 if region == "nan" else MASK
        elif tag == 0x6EA01C00:
            q[d] = blend(b, a, q[d])
        elif tag == 0x6EE01C00:
            q[d] = blend(b, q[d], a)
        elif tag == 0x6E601C00:
            q[d] = blend(q[d], a, b)
        elif w & 0xFFFFFC00 == 0x4EA1B800:
            check(a == exponent_argument(), "wrong SIMD scale exponent")
            q[d] = RAW
        elif tag == 0x4EA06400:
            check((a, b) == (RAW, (-150) & MASK), "wrong lower exponent clamp")
            q[d] = ("lower",)
        elif tag == 0x4EA06C00:
            check((a, b) == (("lower",), 128), "wrong upper exponent clamp")
            q[d] = ("clamp",)
        elif tag == 0x4EA03400:
            check(a == RAW and b in (127, (-127) & MASK), "wrong exponent regime")
            q[d] = MASK if (scale == "high" if b == 127 else scale != "low") else 0
        elif w & 0xFFFFFC00 == 0x4E21D800:
            check(a == ("clamp",), "wrong integer-to-float")
            q[d] = N
        elif w & 0xFFFFFC00 == 0x4F375400:
            check(a == ("clamp",), "wrong exponent SHL")
            q[d] = ("shifted",)
        elif tag == 0x4EA08400:
            check(
                a == ("shifted",) and b in (0x7E800000, ONE), "wrong power scale bits"
            )
            q[d] = ("power_n_plus_126",) if b == 0x7E800000 else ("power_n",)
        elif tag in (0x6E201C00, 0x4E601C00, 0x4E201C00):
            check(isinstance(a, int) and isinstance(b, int), "wrong flag-mask input")
            q[d] = (
                a ^ b if tag == 0x6E201C00 else a & ~b if tag == 0x4E601C00 else a & b
            ) & MASK
        else:
            raise ValueError(f"unsupported SiLU vector instruction at {pc:#x}: {w:#x}")
    block(code, 0xB3ABE0, [0x3C810524, 0x54FFF801], "wrong SiLU vector store/backedge")
    check(
        all(q[k] == v for k, v in constant_bank.items()),
        "vector trip clobbers loop constant",
    )
    return q[4]


def scalar_lane(code, region, scale):
    r, q = load_constants(code, False)
    block(
        code,
        STEP,
        [
            0xBC687818,
            0x1E26030E,
            0x120079CE,
            0x6B0901DF,
            0x54000089,
            0x52AFF80E,
            0x1E2701D9,
            0x14000038,
            0x2F00E419,
            0x1E212300,
            0x540006AC,
            0x1E222300,
            0x54000085,
            0x52AFF00E,
            0x1E2701D9,
            0x14000030,
        ],
        "wrong scalar SiLU classification",
    )
    check(
        (r[9], q[1], q[2]) == (INF, f32(103.97208404541016), f32(-88.72283935546875)),
        "wrong scalar SiLU saturation thresholds",
    )
    q[24] = ARG
    if region != "interior":
        q[25] = {"nan": NAN, "positive_saturation": 0, "negative_saturation": INF}[
            region
        ]
    else:
        block(
            code,
            0xB3ACD0,
            [
                0x1E214319,
                0x4EA41C9A,
                0x1E250B1B,
                0x6E791C7A,
                0x1E3B2B5A,
                0x1E38034E,
                0x310259DF,
                0x1A8AC1CF,
                0x710201FF,
                0x1A8BB1EF,
                0x7101FDDF,
                0x1E2201FA,
            ],
            "wrong scalar exponent conversion",
        )
        check(
            (q[4], q[3], r[10], r[11]) == (0x7FFFFFFF, HALF, (-150) & MASK, 128),
            "wrong scalar clamp or signed half",
        )
        rounded = fop("add", blend(q[4], q[3], neg(ARG)), fop("mul", ARG, q[5]))
        check(rounded == exponent_argument(), "wrong scalar rounded exponent")
        q[25], q[26] = neg(ARG), N

        def fp(pc):
            w = instruction(code, pc)
            d = w & 31
            n = (w >> 5) & 31
            m = (w >> 16) & 31
            key = w & 0xFFE0FC00
            check(key in (0x1E202800, 0x1E200800), "wrong scalar polynomial operation")
            q[d] = fop("add" if key == 0x1E202800 else "mul", q[n], q[m])

        for pc in range(0xB3AD00, 0xB3AD50, 4):
            fp(pc)
        block(code, 0xB3AD50, [0x5400008D], "wrong high exponent branch")
        if scale == "high":
            fp(0xB3AD54)
            fp(0xB3AD58)
            block(code, 0xB3AD5C, [0x1400000C], "wrong high exponent return")
        else:
            block(
                code,
                0xB3AD60,
                [0x530921EF, 0x3101F9DF, 0x540000CA],
                "wrong low exponent branch",
            )
            if scale == "low":
                block(code, 0xB3AD6C, [0x0B0C01EE, 0x1E2701DA], "wrong small power")
                check(r[12] == 0x7E800000, "wrong small power constant")
                q[26] = ("power_n_plus_126",)
                fp(0xB3AD74)
                fp(0xB3AD78)
                block(code, 0xB3AD7C, [0x14000004], "wrong low exponent return")
            else:
                block(code, 0xB3AD80, [0x0B0D01EE, 0x1E2701DA], "wrong normal power")
                check(r[13] == ONE, "wrong scalar normal exponent constant")
                q[26] = ("power_n",)
                fp(0xB3AD88)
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
        "wrong SiLU scalar gate/up/backedge",
    )
    return fop("mul", fop("div", ARG, fop("add", q[25], q[0])), UP)


def values(code):
    rows = {}
    for region in ("nan", "positive_saturation", "negative_saturation", "interior"):
        for scale in ("low", "ordinary", "high"):
            source = fop("mul", fop("div", ARG, source_den(region, scale)), UP)
            for name, fn in (("simd", vector_lane), ("scalar", scalar_lane)):
                result = fn(code, region, scale)
                check(
                    result == source, f"{name} SiLU value differs for {region}/{scale}"
                )
            rows[region + "/" + scale] = True
    return rows
