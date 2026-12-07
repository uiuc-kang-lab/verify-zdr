"""Replay the compiled scalar exponential inside attention on exact binary32 words."""

import struct

from norm_reference import INF, QNAN, SIGN, encode, finite, magnitude, op

ENTRY = 0xB3ADE0
START, DELTA, STORE, END = 0xB3B07C, 0xB3B0D4, 0xB3B0BC, 0xB3B250
MASK32 = (1 << 32) - 1
NAN_DELTA, NAN_MAGNITUDE = "arbitrary NaN after subtraction", "magnitude of arbitrary NaN"
COEFFICIENTS = (0.0001984127, 0.0013888889, 0.008333334, 0.041666668, 0.16666667, 0.5, 1.0, 1.0)


def f32(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


def signed(value, bits):
    return (value ^ (1 << (bits - 1))) - (1 << (bits - 1))


def at(code, pc):
    return struct.unpack_from("<I", code, pc - ENTRY)[0]


def target(pc, imm, bits):
    return pc + 4 * signed(imm & ((1 << bits) - 1), bits)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def coefficients(code):
    """Recover the constants through the real MOVZ/MOVK, FMOV and STP operands."""
    regs, simd, slots = {}, {}, {}
    others = {
        0xB3AE7C: 0xA9012BEB,
        0xB3AE8C: 0x91004108,
        0xB3AE98: 0xF9002BE8,
        0xB3AEA0: 0xD37EF529,
        0xB3AEC0: 0xF9001FE9,
    }
    for pc in range(0xB3AE78, 0xB3AF00, 4):
        ins = at(code, pc)
        d, n = ins & 31, (ins >> 5) & 31
        if ins & 0x7F800000 in (0x52800000, 0x72800000):
            shift = ((ins >> 21) & 3) * 16
            imm = ((ins >> 5) & 0xFFFF) << shift
            regs[d] = (
                imm if ins & 0x7F800000 == 0x52800000 else (regs[d] & ~(0xFFFF << shift)) | imm
            )
        elif ins & 0xFFFFFC00 == 0x1E270000:
            simd[d] = regs[n]
        elif ins == 0x290633E8:
            slots[48], slots[52] = regs[8], regs[12]
        else:
            require(others.get(pc) == ins, f"unexpected constant setup at {pc:#x}")
            if pc in (0xB3AE8C, 0xB3AEA0):
                regs.pop(d, None)
    expected = [
        -103.97208404541016,
        88.72283935546875,
        COEFFICIENTS[3],
        COEFFICIENTS[4],
        -0.000001428606765330187,
        COEFFICIENTS[2],
        COEFFICIENTS[0],
        COEFFICIENTS[1],
    ]
    require(
        simd == {8 + i: f32(x) for i, x in enumerate(expected)}
        and slots == {48: f32(-0.693145751953125), 52: f32(1.4426950408889634)},
        "wrong exponential coefficients",
    )
    return simd, slots


def prefix(code):
    # Decode the only score load into S0, FCMP of the running maximum with S0
    # and FCSEL on MI (ordered less-than). Both loads use the same X5 base.
    expected = [
        0x52BFF008,
        0x91000449,
        0x1E270101,
        0xAA0503E8,
        0xBC404500,
        0x1E202020,
        0x1E214C01,
        0xF1000529,
        0x54FFFF81,
        0x2F00E400,
        0xAA0503E8,
        0x91000449,
        0x52AFF00D,
        0x14000007,
    ]
    require(
        [at(code, START + 4 * i) for i in range(len(expected))] == expected,
        "wrong maximum or numerator loop prelude",
    )
    require(
        at(code, 0xB3B0CC) == 0xBD400102 and at(code, 0xB3B0D0) == 0x1E213842,
        "wrong score reload or maximum subtraction",
    )


def compare(a, b, condition):
    """A64 FCMP unordered sets NZCV to 0011."""
    if magnitude(a) > INF or magnitude(b) > INF:
        return condition == 13
    if a == SIGN | INF:
        ordering = 0 if b == a else -1
    elif b == SIGN | INF:
        ordering = 1
    elif a == INF:
        ordering = 0 if b == a else 1
    elif b == INF:
        ordering = -1
    else:
        ordering = (finite(a) > finite(b)) - (finite(a) < finite(b))
    return {4: ordering < 0, 13: ordering <= 0}[condition]


def exponential(code, constants, slots, delta, dn):
    # Inputs at this cut: S2 holds the score difference, W13 is +infinity's
    # bit pattern. No incoming flags, other scratch registers or memory are read.
    pc, path = DELTA, []
    w, s = {13: INF}, {**constants, 2: delta}
    flags = None

    def condition(cond):
        kind, a, b = flags
        if kind == "fp":
            return compare(a, b, cond)
        if a == NAN_MAGNITUDE:
            require(b == INF and cond == 8, "unchecked use of arbitrary NaN bits")
            return True
        if cond == 8:
            return a > b
        x, y = signed(a, 32), signed(b, 32)
        return {10: x >= y, 11: x < y, 12: x > y, 13: x <= y}[cond]

    while pc != STORE:
        require(
            0xB3B0B4 <= pc <= 0xB3B1E4 and pc not in path, "unexpected exponential control flow"
        )
        path.append(pc)
        ins = at(code, pc)
        d, n, m = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31
        op32 = ins & 0xFFFFFC00
        next_pc = pc + 4
        if op32 == 0x1E260000:
            w[d] = s[n]
        elif op32 == 0x1E270000:
            s[d] = w[n]
        elif ins & 0xFFFFFC00 == 0x12007800:
            w[d] = NAN_MAGNITUDE if w[n] == NAN_DELTA else w[n] & 0x7FFFFFFF
        elif ins & 0xFFE0FC1F == 0x6B00001F:
            flags = ("int", w[n], w[m])
        elif ins & 0xFFE0FC1F == 0x1E202000:
            flags = ("fp", s[n], s[m])
        elif ins & 0xFF000010 == 0x54000000:
            if condition(ins & 15):
                next_pc = target(pc, ins >> 5, 19)
        elif ins >> 26 == 0b000101:
            next_pc = target(pc, ins, 26)
        elif ins & 0x7F800000 in (0x52800000, 0x12800000):
            val = ((ins >> 5) & 0xFFFF) << (16 * ((ins >> 21) & 3))
            w[d] = val if ins & 0x7F800000 == 0x52800000 else (~val) & MASK32
        elif ins & 0xFFFFFFE0 == 0x2F00E400:
            s[d] = 0
        elif ins == 0x1E2C1005:
            s[5] = f32(0.5)
        elif ins == 0x1E2E1004:
            s[4] = f32(1.0)
        elif ins == 0x6F046403:
            s[3] = 0x7FFFFFFF
        elif ins == 0x0F0367E3:
            s[3] = 0x7F000000
        elif ins & 0xFFE0FC00 == 0x6E601C00:
            s[d] = (s[d] & s[n]) | ((~s[d]) & s[m])
        elif ins & 0xFFC003E0 == 0xBD4003E0:
            s[d] = slots[((ins >> 10) & 0xFFF) * 4]
        elif ins & 0xFFE0FC00 in (0x1E200800, 0x1E202800):
            kind = "mul" if ins & 0xFFE0FC00 == 0x1E200800 else "add"
            s[d] = op(kind, s[n], s[m], dn)
        elif op32 == 0x1E380000:
            # Executed only for inputs within the checked finite saturation thresholds.
            w[d] = min(2**31 - 1, max(-(2**31), int(finite(s[n])))) & MASK32
        elif op32 == 0x1E220000:
            s[d] = encode(signed(w[n], 32))
        elif ins & 0xFFC0001F in (0x3100001F, 0x7100001F):
            k = (ins >> 10) & 0xFFF
            flags = ("int", w[n], ((-k) if ins & 0xFFC0001F == 0x3100001F else k) & MASK32)
        elif ins & 0xFFE00C00 == 0x1A800000:
            w[d] = w[n] if condition((ins >> 12) & 15) else w[m]
        elif ins == 0x530921AD:
            w[13] = (w[13] << 23) & MASK32
        elif ins & 0xFFE0FC00 == 0x0B000000:
            w[d] = (w[n] + w[m]) & MASK32
        else:
            raise ValueError(f"unmodeled exponential instruction {ins:#010x} at {pc:#x}")
        pc = next_pc
    return s[3], path
