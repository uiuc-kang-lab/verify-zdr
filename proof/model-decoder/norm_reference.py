"""Independent exact-rational binary32 arithmetic for finite test vectors."""

from fractions import Fraction
from functools import lru_cache

INF, QNAN, SIGN = 0x7F800000, 0x7FC00000, 0x80000000


def magnitude(x):
    return x & (SIGN - 1)


@lru_cache(maxsize=8192)
def finite(x):
    sign = -1 if x & SIGN else 1
    exp, sig = (x >> 23) & 255, x & 0x7FFFFF
    if exp == 255:
        raise ValueError("non-finite bit pattern")
    return sign * (sig + (1 << 23 if exp else 0)) * Fraction(2) ** (max(1, exp) - 150)


def encode(value, zero_sign=0):
    if not value:
        return zero_sign
    sign = SIGN if value < 0 else 0
    value = abs(value)
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value < Fraction(2) ** exponent:
        exponent -= 1
    significand = round(value / Fraction(2) ** (max(exponent, -126) - 23))
    if significand == 1 << 24:
        exponent += 1
        significand >>= 1
    if exponent > 127:
        return sign | INF
    if significand < 1 << 23:
        return sign | significand
    return sign | ((max(-126, exponent) + 127) << 23) | (significand - (1 << 23))


@lru_cache(maxsize=8192)
def op(kind, a, b, dn):
    for signalling in (True, False):
        for x in (a, b):
            if magnitude(x) > INF and (not bool(x & 0x400000)) == signalling:
                return QNAN if dn else x | 0x400000
    x, y = magnitude(a), magnitude(b)
    sign = (a ^ b) & SIGN
    if kind == "add":
        if x == INF and y == INF and sign:
            return QNAN
        if x == INF or y == INF:
            return a if x == INF else b
        return encode(finite(a) + finite(b), a & b & SIGN)
    if kind == "mul":
        if (x == INF and y == 0) or (y == INF and x == 0):
            return QNAN
        if INF in (x, y):
            return sign | INF
        return encode(finite(a) * finite(b), sign)
    if kind != "div":
        raise ValueError(kind)
    if (x == y == 0) or (x == y == INF):
        return QNAN
    if x == INF or y == 0:
        return sign | INF
    return sign if y == INF else encode(finite(a) / finite(b), sign)


def root(x):
    if magnitude(x) == 0:
        return x
    if x & SIGN or magnitude(x) > INF:
        return QNAN
    if x == INF:
        return INF
    target = finite(x)
    low, high = 0, 0x7F7FFFFF
    while low + 1 < high:
        mid = (low + high) // 2
        if finite(mid) ** 2 <= target:
            low = mid
        else:
            high = mid
    half = (finite(low) + finite(high)) / 2
    return high if target > half**2 or (target == half**2 and low & 1) else low


def expected(xs, ws, dn):
    total = 0
    for x in xs:
        total = op("add", total, op("mul", x, x, dn), dn)
    arg = op("add", op("div", total, 0x44800000, dn), 0x358637BD, dn)
    scale = op("div", 0x3F800000, root(arg), dn)
    return [op("mul", op("mul", scale, x, dn), w << 16, dn) for x, w in zip(xs, ws)]


def tile(values):
    return [values[i % len(values)] for i in range(1024)]


def samples():
    weights = tile([0x3F80, 0xBF80, 0x4000, 0x3F00, 0x0001, 0x8000, 0x7F7F])
    inputs = [
        ("signed_zero", tile([0, SIGN])),
        ("subnormal", tile([1, SIGN | 1, 0x7FFFFF, 0x800000])),
        ("overflow", tile([0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000])),
        ("infinity", tile([0xFF800000, 0x7F800000, 0x80000000, 1])),
        ("signalling_payload", tile([0xFFA12345, 0x7FC23456, 0x7F801234, 0x3F800000])),
        ("rounding", tile([0x3F800001, 0x3EAAAAAB, 0xC5800001, 0x40000001, 0x3EFFFFFF])),
        ("fold_order", [0x45800000] + [0x3F800000] * 1023),
        ("gradual_output", tile([0x1, 0x8C432101, 0x3D449695, 0x43910509])),
    ]
    for name, xs in inputs:
        yield name, xs, weights
    yield "weight_nan_modes", inputs[-1][1], tile([0x7F81, 0xFF81, 0xFFC1, 0x7FC5, 0x7F80, 0xFF80])
