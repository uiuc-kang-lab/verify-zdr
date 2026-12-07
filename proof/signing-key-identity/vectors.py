"""Exercise the verified executable against independent SEC 1 decoding."""

import hashlib
import importlib.util
import struct
import subprocess

from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from stage import HERE

P = (1 << 384) - (1 << 128) - (1 << 96) + (1 << 32) - 1
B = int(
    "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5"
    "013875ac656398d8a2ed19d2a85c8edd3ec2aef",
    16,
)


def word(n):
    return n.to_bytes(48, "big")


def historical():
    src = HERE.parent / "client-p384/vectors.py"
    spec = importlib.util.spec_from_file_location("original_aws_signature_vectors", src)
    module = importlib.util.module_from_spec(spec)
    import sys

    sys.path.insert(0, str(src.parent))
    spec.loader.exec_module(module)
    return sorted({public for public, _, _ in module.historical_signatures()}), module.FIXTURE


def exercise(binary):
    archive, fixture = historical()
    if len(archive) != 5:
        raise ValueError("unexpected distinct published key count")
    rows = {}

    def case(raw, kind):
        rows.setdefault(raw, kind)

    for point in archive:
        x = int.from_bytes(point[1:49], "big")
        y = int.from_bytes(point[49:], "big")
        encoded = bytes([2 + y % 2]) + word(x)
        for v in (y, P - y):
            case(b"\x04" + word(x) + word(v), "valid uncompressed")
            case(bytes([2 + v % 2]) + word(x), "valid compressed")
        off_y = (y + 2) % P
        if off_y % 2 != y % 2 or off_y * off_y % P == (x * x * x - 3 * x + B) % P:
            raise ValueError("same-parity off-curve witness failed")
        case(b"\x04" + word(x) + word(off_y), "same-X same-parity off-curve substitution")
        case(b"\x06" + point[1:], "unsupported hybrid tag")
        case(b"\x07" + point[1:], "unsupported hybrid tag")
        case(encoded[:-1], "truncated point")

    orphan = next(i for i in range(128) if pow((i**3 - 3 * i + B) % P, (P - 1) // 2, P) == P - 1)
    for tag in (2, 3):
        case(bytes([tag]) + word(orphan), "compressed X without a root")
        case(bytes([tag]) + word(P), "out-of-range compressed X")
    for x, y in ((P, 0), (0, P), (0, 0), (1, 2)):
        case(b"\x04" + word(x) + word(y), "rejected uncompressed coordinate")
    for raw in (
        b"",
        b"\x00",
        b"\xff",
        b"\xff\xff",
        b"\x02",
        b"\x00" * 49,
        b"\x00" * 97,
        b"\xfe" * 200,
    ):
        case(raw, "invalid format")

    def framed(chunks):
        return b"".join(struct.pack(">I", len(item)) + item for item in chunks)

    expected = []
    valid = {}
    invalid = {}
    for raw, kind in rows.items():
        # The verifier profile excludes hybrid/infinity/other SEC 1 encodings.
        allowed = (len(raw) == 49 and raw[0] in (2, 3)) or (len(raw) == 97 and raw[0] == 4)
        point = None
        if allowed:
            try:
                point = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP384R1(), raw)
            except ValueError:
                pass
        if point is not None:
            key = point.public_bytes(Encoding.X962, PublicFormat.CompressedPoint)
            valid.setdefault(key, set()).add(raw)
        else:
            key = (
                raw
                if len(raw) == 49 and raw[0] in (2, 3) and int.from_bytes(raw[1:], "big") < P
                else b"\xff" + raw
            )
            if key in invalid:
                raise ValueError("two invalid wire inputs aliased")
            invalid[key] = raw
        expected.append(key)
    if set(valid) & set(invalid) or any(len(fiber) != 2 for fiber in valid.values()):
        raise ValueError("unexpected identity fibers")
    wire = framed(rows)
    result = subprocess.run([binary], input=wire, capture_output=True, check=True, timeout=90)
    if result.stderr or result.stdout != framed(expected):
        raise ValueError("verified normalizer returned different keys")
    return dict(
        cases=len(rows),
        valid_points=len(valid),
        invalid_singletons=len(invalid),
        classes={tag: list(rows.values()).count(tag) for tag in sorted(set(rows.values()))},
        unliftable_compressed_x=orphan,
        archived_keys=len(archive),
        fixture_sha256=hashlib.sha256(fixture.read_bytes()).hexdigest(),
        input_sha256=hashlib.sha256(wire).hexdigest(),
        output_sha256=hashlib.sha256(result.stdout).hexdigest(),
    )
