"""Compare both SEC 1 forms for the five already-published AWS public keys."""
from hashlib import sha256
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives import serialization
from dispatch import P, B, GX, GY
from observe import certificates


def decode(data):
    if len(data) == 49 and data[0] in (2, 3):
        x = int.from_bytes(data[1:], 'big')
        if x >= P:
            return None
        a = (x**3-3*x+B) % P
        c = pow(a, (P+1)//4, P)
        odd = data[0]-2
        if c*c % P != a or (c == 0 and odd):
            return None
        return x, c if c % 2 == odd else P-c
    if len(data) == 97 and data[0] == 4:
        x = int.from_bytes(data[1:49], 'big')
        y = int.from_bytes(data[49:], 'big')
        if x < P and y < P and (y*y-(x**3-3*x+B)) % P == 0:
            return x, y
    return None


def library_decode(data):
    try:
        pub = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP384R1(), data).public_numbers()
        return pub.x, pub.y
    except ValueError:
        return None


def run(root, archived):
    source = root / 'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin'
    root_der = root / 'tee/nitro/aws-root.der'
    document = source.read_bytes()
    sha = lambda b: sha256(b).hexdigest()
    if sha(document) != archived['document_sha256'] or sha(root_der.read_bytes()) != archived['root_sha256']:
        raise ValueError('wrong archived public inputs')
    chain = certificates(document, root_der.read_bytes())
    native = archived['cpus']['max']
    expected = [q['parent_key_sha256'] for q in native['links']] + [native['returned_leaf_point_sha256']]
    cases = {}
    def enc(x):
        return x.to_bytes(48, 'big')

    def agree(data, result):
        if decode(data) != result or library_decode(data) != result:
            raise ValueError('public SEC 1 cross-check failed')

    for cert, pin in zip(chain, expected, strict=True):
        raw = cert.point
        if sha(raw) != pin:
            raise ValueError('different archived public key')
        key = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP384R1(), raw)
        pub = key.public_numbers()
        compressed = key.public_bytes(serialization.Encoding.X962, serialization.PublicFormat.CompressedPoint)
        agree(raw, (pub.x, pub.y))
        agree(compressed, (pub.x, pub.y))
        agree(bytes([compressed[0] ^ 1]) + compressed[1:], (pub.x, P-pub.y))
        cases[cert.name] = dict(uncompressed_sha256=pin, compressed_sha256=sha(compressed),
                                compressed_tag=compressed[0], opposite_root_checked=True)
    nonsquare = next(x for x in range(100) if pow((x**3-3*x+B) % P, (P-1)//2, P) == P-1)
    controls = {'empty': b'', 'infinity': b'\0', 'truncated': b'\2'+enc(GX)[:-1],
                'trailing': b'\2'+enc(GX)+b'\0', 'unsupported_tag': b'\5'+enc(GX),
                'compressed_x_equal_p': b'\2'+enc(P), 'uncompressed_x_equal_p': b'\4'+enc(P)+enc(GY),
                'uncompressed_y_equal_p': b'\4'+enc(GX)+enc(P), 'wrong_y': b'\4'+enc(GX)+enc((GY+1)%P),
                'nonsquare_even': b'\2'+enc(nonsquare), 'nonsquare_odd': b'\3'+enc(nonsquare)}
    for raw in controls.values():
        agree(raw, None)
    return dict(archived_points=cases, negatives={k: sha(v) for k,v in controls.items()},
                nonsquare_x=nonsquare), (source, root_der)
