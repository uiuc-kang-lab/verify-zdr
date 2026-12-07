"""Public Curve25519 cofactor-class evaluation and independent point-arithmetic checks."""

import hashlib
import json
import random
from collections import Counter

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import x25519

P = 2**255 - 19
A = 486662
ORDER = 2**252 + 27742317777372353535851937790883648493
TWIST_ORDER = (2 * P + 2 - 8 * ORDER) // 4
TORSION8 = bytes.fromhex(
    "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800"
)


def encode(x):
    return x.to_bytes(32, "little")


def decode(wire):
    if len(wire) != 32:
        raise ValueError("expected a 32-byte RFC 7748 input")
    return (int.from_bytes(wire, "little") % (2**255)) % P


def public_class(wire):
    u = decode(wire)
    if u == 0:
        return bytes(32)
    # The stock x-only ladder represents [1]P by this projective multiple of (u,1).
    x, z = 4 * u**2 % P, 4 * u % P
    for _ in range(3):
        x, z = (x**2 - z**2) ** 2 % P, 4 * x * z * (x**2 + A * x * z + z**2) % P
    return encode(x * pow(z, P - 2, P) % P) if z else bytes(32)


def lift(wire):
    x = decode(wire)
    rhs = (x**3 + A * x**2 + x) % P
    d = 1 if rhs == 0 or pow(rhs, (P - 1) // 2, P) == 1 else 2
    square = rhs * pow(d, -1, P) % P
    y = pow(square, (P + 3) // 8, P)
    if y * y % P != square:
        y = y * pow(2, (P - 1) // 4, P) % P
    assert d * y * y % P == rhs
    return d, (x, y)


def add(d, point, other):
    if point is None:
        return other
    if other is None:
        return point
    x, y = point
    u, v = other
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = (3 * x * x + 2 * A * x + 1) * pow(2 * d * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    out = (d * slope * slope - A - x - u) % P
    return out, (slope * (x - out) - y) % P


def multiply(d, point, n):
    ans = None
    while n:
        if n & 1:
            ans = add(d, point, ans)
        point = add(d, point, point)
        n //= 2
    return ans


def projected(point):
    return encode(0 if point is None else point[0])


def check():
    rng = random.Random(0x2551908)
    counts = Counter()
    transcript = hashlib.sha256()

    def compare(wire):
        d, point = lift(wire)
        target = multiply(d, point, 8)
        actual = public_class(wire)
        assert actual == projected(target)
        counts["curve" if d == 1 else "twist"] += 1
        if target is None:
            counts["infinity"] += 1
        transcript.update(wire + actual)
        return actual

    for wire in (encode(i) for i in [*range(40), *(P + j for j in range(-20, 19))]):
        value = compare(wire)
        assert value == compare(encode(int.from_bytes(wire, "little") + 2**255))
        counts["top_bit_alias"] += 1
    for x in range(19):
        assert compare(encode(x)) == compare(encode(P + x))
        counts["field_alias"] += 1
    for _ in range(256):
        compare(rng.randbytes(32))
    for wire in (
        bytes(32),
        encode(1),
        encode(P - 1),
        encode(P),
        encode(P + 1),
        TORSION8,
        bytes.fromhex(
            "5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157"
        ),
    ):
        assert compare(wire) == bytes(32)
        counts["low_order_zero"] += 1

    d, torsion = lift(TORSION8)
    assert (
        d == 1
        and multiply(d, torsion, 4) is not None
        and multiply(d, torsion, 8) is None
    )
    for _ in range(16):
        secret = x25519.X25519PrivateKey.from_private_bytes(rng.randbytes(32))
        wire = secret.public_key().public_bytes(
            serialization.Encoding.Raw, serialization.PublicFormat.Raw
        )
        d, point = lift(wire)
        assert d == 1 and multiply(d, point, ORDER) is None
        value = compare(wire)
        assert value != bytes(32)
        alias = add(d, point, torsion)
        alias_wire = projected(alias)
        assert alias_wire != wire and compare(alias_wire) == value
        assert projected(multiply(d, point, 4)) != projected(multiply(d, alias, 4))
        assert secret.exchange(
            x25519.X25519PublicKey.from_public_bytes(wire)
        ) == secret.exchange(x25519.X25519PublicKey.from_public_bytes(alias_wire))
        counts["honest_and_torsion_translate"] += 1
        q = rng.randbytes(32)
        while lift(q)[0] != 2:
            q = rng.randbytes(32)
        two, twisted = lift(q)
        cleared = multiply(two, twisted, 8)
        assert cleared is not None and multiply(two, cleared, TWIST_ORDER) is None
        assert compare(q) != value
        counts["honest_and_twist"] += 1
    return {
        "seed": "0x2551908",
        "case_counts": dict(sorted(counts.items())),
        "ordered_wire_and_class_sha256": transcript.hexdigest(),
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
