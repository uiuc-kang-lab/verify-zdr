"""Use a real client first flight and the framed responder's returned channel on public test records."""
import hashlib
import json
import struct

from check_client_writer_vectors import LAYOUT as WRITER_LAYOUT, client, client_constants
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from responder_owner_vectors import BASE, HERE, NAME, STATIC, digest, exchange, flight, hkdf, invoke


def run(service, selected_client, work, framed, layout, clang, lld, qemu):
    client_layout = {}
    for path in (*client.LAYOUTS, WRITER_LAYOUT):
        client_layout.update(json.loads(path.read_bytes()))
    client_constants(selected_client.read_bytes(), client_layout)
    cdir, sdir = work / 'client-vectors', work / 'service-vectors'
    cdir.mkdir()
    sdir.mkdir()
    first = build_linked_runner(selected_client, cdir, clang, lld, client_layout,
                                (STATIC / 'client_initiate_record_vectors.S').read_text(), client.client.IMAGE)
    base = (HERE / 'responder_owner_service.S').read_text()
    service_src = (base[:base.index('    bl finish\n')] + '    bl finish\n' +
                   (HERE / 'framed_owner_open.S').read_text() + base[base.index('fill_random:'):])
    services = {'build_responder': layout['build_responder'], 'channel_open': layout['channel'],
                'finish': json.loads((HERE / 'finished-channel-layout.json').read_bytes())['finish']}
    server = build_linked_runner(service, sdir, clang, lld, services, service_src, framed)
    sizes = (9, 32, 65, 129, 257)
    results = {}
    for cpu in ('max', 'cortex-a53'):
        transcript = hashlib.sha256()
        for n in sizes:
            prefix = struct.pack('<I', n)
            static, alice, ephemeral, binding = (digest(prefix + bytes([i])) for i in range(4))
            remote, pub = exchange(static, BASE), exchange(alice, BASE)
            h0 = digest(digest(NAME + binding) + remote)
            ck1, h1, expected_first = flight(NAME, h0, alice, remote)
            final_ck, _, reply = flight(ck1, h1, ephemeral, pub)
            t1, t2 = hkdf(final_ck, b'')
            client_output = invoke(qemu, cpu, first, alice + remote + binding)
            require(client_output[:48] == expected_first and len(client_output) == 257, 'wrong selected client flight')
            header = static + remote + binding + ephemeral + client_output[:48]
            plain = hashlib.shake_256(digest(prefix)).digest(n)
            cipher = ChaCha20Poly1305(t1).encrypt(bytes(12), plain, b'')
            wrong_key = ChaCha20Poly1305(t2).encrypt(bytes(12), plain, b'')
            wrong_nonce = ChaCha20Poly1305(t1).encrypt(bytes(4) + b'\x01' + bytes(7), plain, b'')
            altered = cipher[:-1] + bytes([cipher[-1] ^ 1])
            for wire, expected in ((cipher, reply + b'\0' + struct.pack('<Q', n) + plain),
                                   *((w, reply + b'\1' + bytes(n)) for w in (wrong_key, wrong_nonce, altered))):
                got = invoke(qemu, cpu, server, header + struct.pack('<Q', len(wire)) + wire)
                require(got == expected, f'wrong framed handshake reply or first record result on {cpu}, {n} bytes')
                transcript.update(got)
        results[cpu] = transcript.hexdigest()
    return {'accepted_payload_bytes': list(sizes), 'cases_per_cpu': len(sizes) * 4, 'cpu_outputs_sha256': results,
            'rejections': ['other_split_direction', 'nonce_one', 'altered_tag']}
