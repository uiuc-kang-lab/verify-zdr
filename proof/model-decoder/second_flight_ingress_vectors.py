"""Compare real client socket reads/returns with replies from both selected responder images."""
import json
import random
import re
import socket
import struct
import subprocess
import tempfile

from client_second_vectors import BASE, HERE, NAME, STATIC, build_linked_runner, digest, exchange, flight, hkdf, invoke, receive
from kv_lifetime_machine import require


def fixtures(client, services, work, clang, lld, hashes):
    source = (STATIC / 'client_initiate_record_vectors.S').read_text()
    prefix = source[:source.index('    add x0, x26, #1280')]
    prefix = (prefix.replace('sub sp, sp, #2, lsl #12', 'sub sp, sp, #5, lsl #12')
              .replace('mov x26, sp', 'add x26, sp, #3, lsl #12').replace('#96', '#104')
              .replace('add x19, x26, #512', 'add x19, sp, #0xb80'))
    prefix = prefix.replace('_start:\n', '_start:\n'+(HERE / 'second_flight_ingress_runtime.S').read_text())
    # The success-only fixture holds provider fields on its stack. On failure
    # the original Rust destructors release all three owned provider boxes.
    for offset, size in ((2112,64),(2240,112),(2432,32)):
        prefix = prefix.replace(f'add x10, x26, #{offset}',
            f'mov x0,#1\n    mov x1,#{size}\n    ldr x16,=0x560994\n    blr x16\n    cbz x0,fail\n    mov x10,x0')
    prefix = prefix.replace('    adr x9, fill_random',
        '    stp xzr,xzr,[x11]\n    mov x9,#1\n    str x9,[x11,#16]\n    adr x9, fill_random')
    body = (HERE / 'client_second_socket.S').read_text().replace('msr tpidr_el0, x9','nop')
    row = json.loads((HERE / 'responder-owner-client-layout.json').read_bytes())['client_connect']
    d = work/'client'
    d.mkdir()
    guest = build_linked_runner(client, d, clang, lld, {'client_connect': row},
        prefix+'.set client_ready_call,client_connect+0x95c\n'+body+source[source.index('fill_random:'):], hashes['client'])
    servers = {}
    layout = {k: json.loads(p.read_bytes())[k] for k, p in (
        ('finish', HERE / 'finished-channel-layout.json'), ('build_responder', STATIC / 'responder-initial-layout.json'))}
    for name, elf in services.items():
        d = work/name
        d.mkdir()
        entries = layout.copy()
        if name == 'framed':
            record = json.loads((HERE / 'framed-responder-owner-evidence.json').read_bytes())
            require(record['service_elf'] == hashes[name], 'wrong framed responder build record')
            entries['build_responder'] = record['native_bindings']['owner_entries']['build_responder']
        servers[name] = build_linked_runner(elf, d, clang, lld, entries,
            (HERE / 'responder_owner_service.S').read_text(), hashes[name])
    return guest, servers


def cases(client, services, work, clang, lld, qemu, hashes):
    guest, servers = fixtures(client, services, work, clang, lld, hashes)
    rng = random.Random(20261128252)
    a, static, b, binding = (rng.randbytes(32) for _ in range(4))
    remote = exchange(static, BASE)
    ck, h, first = flight(NAME, digest(digest(NAME+binding)+remote), a, remote)
    ck2, _, second = flight(ck, h, b, exchange(a, BASE))
    t1, t2 = hkdf(ck2, b'')
    results = {}
    for cpu in ('max', 'cortex-a53'):
        for profile, server in servers.items():
            material = invoke(qemu, cpu, server, static+remote+binding+b+first)
            require(material == b'\x01'+second+t2+t1, 'selected real responder disagrees with X25519/HKDF/AEAD reference')
            reply = material[1:49]
            # Pass the selected native writer bytes unchanged except in the
            # changed-tag control. Other cases check ordinary EOF and framing.
            samples = [('exact', 48, reply, 52, 0), ('changed_tag', 48, reply[:-1]+bytes([reply[-1]^1]), 52, 4),
                       ('eof_body', 48, reply[:31], 35, 3), ('eof_header', None, b'\0\0', 2, 3)]
            samples += [('length_'+str(n), n, reply[:n] if 1 <= n < 48 else b'',
                         4+n if 1 <= n < 48 else 4, 4) for n in (0, 1, 31, 47, 49, 0x80000000, 0xffffffff)]
            for name, declared, payload, consumed, err in samples:
                external, inherited = socket.socketpair()
                with external, inherited, tempfile.TemporaryFile() as inp:
                    fd = inherited.fileno()
                    external.settimeout(10)
                    inp.write(a+remote+binding+struct.pack('<Q', fd))
                    inp.seek(0)
                    with subprocess.Popen([qemu, '-strace', '-cpu', cpu, guest], stdin=inp, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, pass_fds=(fd,)) as proc:
                        try:
                            inherited.close()
                            try:
                                first_wire = receive(external, 52)
                            except ValueError as exc:
                                _, trace = proc.communicate(timeout=10)
                                raise ValueError(f'{profile}/{cpu}/{name}: {trace.decode()[-1200:]}') from exc
                            require(first_wire == struct.pack('>I', 48)+first, 'incorrect native client first flight')
                            data = payload if declared is None else struct.pack('>I', declared)+payload
                            for i in range(0, len(data), 3):
                                external.sendall(data[i:i+3])
                            external.shutdown(socket.SHUT_WR)
                            out, trace = proc.communicate(timeout=10)
                            require(proc.returncode == 0 and len(out) == 304, f'{profile}/{cpu}/{name} return {proc.returncode} bytes {len(out)}: {trace.decode()[-1300:]}')
                            counts = [int(v) for v in re.findall(rf'^\d+ recvfrom\({fd},[^\n]*?\) = (\d+)$', trace.decode(), re.MULTILINE)]
                            require(sum(counts) == consumed and bool(0 in counts) == name.startswith('eof'), 'wrong socket prefix/EOF')
                            if err:
                                require((out[0], out[291]) == (err, 2), f'{name}: wrong native error {out[0],out[291]}')
                            else:
                                require(out[:64] == t1+t2 and out[291] == 0 and out[192:288] == first+reply,
                                        'wrong native returned channel or saved transcript')
                            results['/'.join((profile, cpu, name))] = {'received_bytes': consumed, 'result': 'channel' if not err else [err, 2]}
                        finally:
                            if proc.poll() is None:
                                proc.kill()
                                proc.wait()
    return results
