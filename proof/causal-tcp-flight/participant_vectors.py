"""Drive the ordinary interactive participant with full, partial and rejected first flights."""
import hashlib
import hmac
import json
from pathlib import Path
import subprocess

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305


def digest(data):
    return hashlib.sha256(data).digest()


def fixture(label, client_label=None):
    def seed(tag, role):
        return digest(f'fv-zdr/committed-tcp/v1/{tag}/{role}'.encode())
    def private(tag, role):
        return X25519PrivateKey.from_private_bytes(seed(tag, role))
    def flight(ck, history, local, remote):
        pub = local.public_key().public_bytes_raw()
        mixed = digest(history + pub)
        prk = hmac.digest(ck, local.exchange(remote), 'sha256')
        next_ck = hmac.digest(prk, b'\x01', 'sha256')
        key = hmac.digest(prk, next_ck + b'\x02', 'sha256')
        tag = ChaCha20Poly1305(key).encrypt(bytes(12), b'', mixed)
        return next_ck, digest(mixed + tag), b'\0\0\0\x30' + pub + tag
    protocol = b'Noise_NK_25519_ChaChaPoly_SHA256'
    s, e, b = (seed(label, role) for role in ('service','response','binding'))
    local = private(client_label or label, 'client')
    service = private(label, 'service').public_key()
    history = digest(digest(protocol + b) + service.public_bytes_raw())
    ck, history, first = flight(protocol, history, local, service)
    _, _, second = flight(ck, history, private(label, 'response'), local.public_key())
    return tuple(x.hex() for x in (s, e, b)), first, second


def check(exe, root):
    root = Path(root)
    before = root/'proof/committed-tcp-reader/evidence.json'
    assert hashlib.sha256(before.read_bytes()).hexdigest() == 'f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108'
    prior = json.loads(before.read_bytes())['observations']['identities']
    a, b = fixture('A'), fixture('B')
    fresh = fixture('A', 'different-client-first')
    for label, (_, first, second) in [('A',a),('B',b)]:
        assert digest(first).hex() == prior[label]['first'] and digest(second).hex() == prior[label]['second']
    with subprocess.Popen([exe], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        def turn(line):
            child.stdin.write(line+'\n'); child.stdin.flush()
            result = child.stdout.readline().rstrip('\n')
            if not result:
                raise ValueError('participant gave no protocol reply')
            return result
        def expect(line, reply):
            actual = turn(line)
            if actual != reply:
                raise ValueError(f'{line.split()[0]}: expected {reply}, got {actual}')
        def bind(owner, material):
            expect(f"BEGIN {owner} {' '.join(material[0])}", f'BOUND {owner}')
        def first(owner, frame, reply='READY'):
            expect(f'FIRST {owner} {frame.hex()}', f'{reply} {owner}')
        def take(owner, n):
            reply = turn(f'TAKE {owner} {n}')
            kind, got, data = reply.split()
            assert (kind, int(got)) == ('DATA',owner)
            return bytes.fromhex(data)

        bind(1,a); bind(3,b)
        expect('TAKE 1 1','ERROR 1')
        first(1,a[1]); first(3,b[1])
        expect('TAKE 1 0','ERROR 1')
        prefix = take(1,4)
        # This count is selected after receipt of the prior actual return.
        n = 13 if prefix[-1] == 48 else 1
        b_prefix = take(3,n)
        expect('STOP 3','STOPPED 3'); expect('TAKE 3 99','STOPPED 3')
        rest = take(1,2**30)
        expect('TAKE 1 1','DONE 1')
        assert prefix+rest == a[2] and b_prefix == b[2][:n] and n==13

        # Same enrollment, different valid first, different ensuing authenticated wire.
        bind(7,fresh); first(7,fresh[1]); changed=take(7,52)
        assert changed==fresh[2] and changed!=a[2] and changed[:36]==a[2][:36]
        bind(8,a); first(8,b[1], 'REJECTED'); expect('TAKE 8 52','ERROR 8')
        bind(9,a); first(9,b'\0\0\0\x2f'+a[1][4:],'REJECTED')
        bind(10,a); first(10,a[1][:-1],'REJECTED'); first(10,a[1],'ERROR')
        bind(11,a); expect('STOP 11','STOPPED 11'); expect('TAKE 11 52','STOPPED 11')
        expect('STOP 11','STOPPED 11'); first(11,a[1],'ERROR')
        expect(f"BEGIN 1 {' '.join(a[0])}",'ERROR 1'); first(1,a[1],'ERROR')
        child.stdin.close()
        assert child.wait(timeout=5) == 0
    return {'interleaved_owners':[1,3], 'returned_a': [4,48], 'stopped_b_after':13,
            'fresh_first_changed_replied_bytes': True,'pre_first_positive_outputs':0,
            'rejected_wrong_owner_first':True,'rejected_bad_header_and_length':True}
