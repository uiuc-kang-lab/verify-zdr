"""Evaluate both P-384 equations independently on the exact five published signed messages."""
from hashlib import sha256, sha384
from pathlib import Path
import sys
from dispatch import P, N, B, GX, GY

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent / 'client-certificate-links'))
from observe import certificates, load_archive


def on_curve(point):
    if point is None:
        return True
    x, y = point
    return 0 <= x < P and 0 <= y < P and (y * y - (x**3 - 3 * x + B)) % P == 0


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % P == 0:
            return None
        m = (3 * x * x - 3) * pow(2 * y, -1, P) % P
    else:
        m = (v - y) * pow(u - x, -1, P) % P
    a = (m * m - x - u) % P
    return a, (m * (x - a) - y) % P


def scale(n, point):
    result = None
    for b in bin(n)[2:]:
        result = add(result, result)
        if b == '1':
            result = add(result, point)
    return result


def decode(pb):
    if len(pb) != 97 or pb[0] != 4:
        raise ValueError('unexpected published point encoding')
    pt = int.from_bytes(pb[1:49], 'big'), int.from_bytes(pb[49:], 'big')
    if not on_curve(pt):
        raise ValueError('off-curve published point')
    return pt


def evaluate(digest, raw, q):
    if len(digest) != 48 or len(raw) != 96:
        raise ValueError('unexpected historical signature or digest length')
    e = int.from_bytes(digest, 'big')
    r, s = (int.from_bytes(raw[start:start + 48], 'big') for start in (0, 48))
    if not (0 < r < N and 0 < s < N):
        return None
    w = pow(s, -1, N)
    u1 = e * w % N
    u2 = r * w % N
    k = add(scale(u1, (GX, GY)), scale(u2, q))
    if not on_curve(k):
        raise ValueError('invalid reconstructed public point')
    if k is None or k[0] % N != r:
        return None
    if scale(s, k) != add(scale(e, (GX, GY)), scale(r, q)):
        raise ValueError('inverse-free witness equation differs')
    return k


def run(root, report):
    archive = load_archive()
    file = archive.old.FIXTURE
    document = file.read_bytes()
    root_der = root / 'tee/nitro/aws-root.der'
    chain = certificates(document, root_der.read_bytes())
    sha = lambda data: sha256(data).hexdigest()
    if sha(document) != report['document_sha256'] or sha(root_der.read_bytes()) != report['root_sha256']:
        raise ValueError('different archived document or root')
    native = report['cpus']['max']
    if native != report['cpus']['cortex-a53'] or len(native['links']) != 4:
        raise ValueError('different original-client observations')
    inputs = []
    for parent, child, row in zip(chain, chain[1:], native['links']):
        if child.name != row['child'] or parent.name != row['parent'] or sha(parent.point) != row['parent_key_sha256'] or sha(child.tbs) != row['child_tbs_sha256']:
            raise ValueError('different certificate link')
        inputs.append((parent.name + '/' + child.name, parent.point, child.tbs,
                      child.raw_signature, row, 'raw_signature_sha256'))
    inputs.append(('COSE', chain[-1].point, archive.old.signing_inputs()
                  ['cose'], document[4300:], native['cose'], 'signature_sha256'))
    rows = {}
    for name, point, msg, raw, row, sigfield in inputs:
        digest = sha384(msg).digest()
        if digest.hex() != row['digest_sha384'] or sha(raw) != row[sigfield] or row['verifier_return'] != 1:
            raise ValueError('archived numeric or status input differs')
        q = decode(point)
        witness = evaluate(digest, raw, q)
        if witness is None:
            raise ValueError('published signature failed numerical reconstruction')
        invalid_digest = bytes([digest[0] ^ 1]) + digest[1:]
        if evaluate(invalid_digest, raw, q) is not None:
            raise ValueError('changed public digest passed comparison')
        rows[name] = dict(digest_sha384=digest.hex(), message_sha256=sha(msg), parent_key_sha256=sha(point),
                          signature_sha256=sha(raw), witness_xy_hex=[format(v, '096x') for v in witness],
                          linked_verifier_return=row['verifier_return'], changed_digest_rejected=True)
    return rows, [file, root_der]
