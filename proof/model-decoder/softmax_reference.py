"""Independent binary32 source equations for the production attention exponential."""

from norm_reference import INF, QNAN, SIGN, encode, finite, magnitude, op
from softmax_scalar import f32


def source_exp(x, dn):
    if magnitude(x) > INF:
        return QNAN
    if x == SIGN | INF:
        return 0
    if x == INF:
        return INF
    a = finite(x)
    if a < finite(f32(-103.97208404541016)):
        return 0
    if a > finite(f32(88.72283935546875)):
        return INF
    half = f32(-0.5 if x & SIGN else 0.5)
    raw = int(finite(op("add", op("mul", x, f32(1.4426950408889634), dn), half, dn)))
    n = min(128, max(-150, raw))
    hi = op("mul", encode(n), f32(0.693145751953125), dn)
    lo = op("mul", encode(n), f32(0.000001428606765330187), dn)
    r = op("add", op("add", x, hi ^ SIGN, dn), lo ^ SIGN, dn)
    y = 0
    for c in (0.0001984127, 0.0013888889, 0.008333334, 0.041666668, 0.16666667, 0.5, 1.0, 1.0):
        y = op("add", op("mul", y, r, dn), f32(c), dn)

    def power(k):
        return (k + 127) << 23

    if n > 127:
        return op("mul", op("mul", y, power(127), dn), f32(2.0), dn)
    if n < -126:
        return op("mul", op("mul", y, power(n + 126), dn), power(-126), dn)
    return op("mul", y, power(n), dn)


def source_softmax(scores, dn):
    best = SIGN | INF
    for v in scores:
        if magnitude(v) > INF:
            continue
        if v == best or v == SIGN | INF or best == INF:
            continue
        if best == SIGN | INF or v == INF or finite(best) < finite(v):
            best = v
    numerators = [source_exp(op("add", v, best ^ SIGN, dn), dn) for v in scores]
    total = 0
    for val in numerators:
        total = op("add", total, val, dn)
    return [op("div", v, total, dn) for v in numerators]
