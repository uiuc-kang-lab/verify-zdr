"""Route complete interleaved native client and worker sessions through two independent socket pairs."""
import argparse
import hashlib
import json
import shutil
from pathlib import Path
import re
import socket
import struct
import subprocess
import tempfile
from contextlib import ExitStack

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from check_decoder import HERE, ROOT, IMAGES
from second_flight_ingress_vectors import BASE, NAME, STATIC, build_linked_runner, digest, exchange, fixtures, flight, hkdf
from service_receipt_vectors import executable_offset
from kv_lifetime_machine import require

CLIENT = '4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'
MODEL = 'a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9'
# The original decision stands before each of these ordinary cleanup transfers.
# The fixture reports the verdict and exits without dropping its supplied objects.
EXITS = {0xb05da8: (0x9400012c, 4), 0xb05dec: (0x17ffffd3, 8), 0xb05d44: (0x94000145, 12)}
PROFILES = ('original', 'framed')


def file_hash(path):
    with path.open('rb') as src:
        return hashlib.file_digest(src, 'sha256').hexdigest()


def load(name):
    return json.loads((HERE / name).read_bytes())


def label_exits(path):
    data = bytearray(path.read_bytes())
    entry, = struct.unpack_from('<Q', data, 24)
    for pc, (original, label) in EXITS.items():
        off = executable_offset(data, pc)
        delta = entry + label - pc
        op, = struct.unpack_from('<I', data, executable_offset(data, entry + label))
        require(op >> 26 == 0b000101 and delta % 4 == 0 and -(1 << 27) <= delta < 1 << 27,
                'invalid observability branch')
        require(struct.unpack_from('<I', data, off)[0] == original, 'changed native cleanup')
        struct.pack_into('<I', data, off, 0x14000000 | ((delta // 4) & 0x3ffffff))
    path.write_bytes(data)


def build(work, client, services, clang, lld):
    # Keep the frozen Ready setup used by the native second-flight proof. Its
    # assembler file includes all original ELF load segments after the driver.
    fixtures(client, {}, work, clang, lld, {'client': CLIENT})
    source = (work/'client/main.S').read_text().split('.section .segment0,', 1)[0]
    first, rest = source.split('connect_return:\n', 1)
    _, tail = rest.split('fill_random:\n', 1)
    source = first + (HERE/'paired_client_request.S').read_text() + 'fill_random:\n' + tail
    client_dir = work/'paired-client'
    client_dir.mkdir()
    row = load('responder-owner-client-layout.json')['client_connect']
    client_exe = build_linked_runner(client, client_dir, clang, lld, {'client_connect': row},
                                     source, CLIENT)
    model_setup = (HERE/'encrypted_chat_fixture.S').read_text()
    start = model_setup.index('    mov x0,#0\n    ldr x1,=1192099840')
    end = model_setup.index('    add x23,x26,#0x400')
    setup = model_setup[start:end].replace('    msr tpidr_el0,x8','    // keep the initialized musl TLS')
    server_source = (HERE/'paired_worker.S').read_text().replace('    /* MODEL_AND_PRODUCER */', setup)
    runners = {}
    for i, name in enumerate(PROFILES):
        directory = work/name
        directory.mkdir()
        entries = {k: load('accepted-socket-layout.json')[k] for k in ('worker', 'checked_read')}
        entries['decoder'] = load('layout.json')['decoder']
        entries['build_responder'] = json.loads((STATIC/'responder-initial-layout.json').read_bytes())['build_responder']
        if name == 'framed':
            entries['build_responder'] = load('framed-responder-owner-evidence.json')['native_bindings']['owner_entries']['build_responder']
        exe = build_linked_runner(services[name], directory, clang, lld, entries, server_source, IMAGES[i])
        label_exits(exe)
        runners[name] = exe
    return client_exe, runners


def frame(payload):
    return len(payload).to_bytes(4, 'big') + payload


def client_record(status):
    return b'\x02' + bytes(8) + bytes([status])


class Peer:
    def __init__(self, resources, qemu, exe, cpu, make_input, extra_fds=()):
        outside, inside = socket.socketpair()
        self.socket = resources.enter_context(outside)
        self.socket.settimeout(5400)
        with inside:
            self.fd = inside.fileno()
            config = resources.enter_context(tempfile.TemporaryFile())
            config.write(make_input(self.fd))
            config.seek(0)
            self.log = resources.enter_context(tempfile.TemporaryFile())
            self.child = subprocess.Popen([qemu, '-cpu', cpu, '-strace', exe], stdin=config,
                stdout=subprocess.PIPE, stderr=self.log, pass_fds=(self.fd, *extra_fds))
            resources.callback(self.close)

    def close(self):
        if self.child.poll() is None:
            self.child.kill()
        self.child.wait()
        self.child.stdout.close()

    def transfer(self, expected):
        wire = bytearray()
        while len(wire) < len(expected):
            chunk = self.socket.recv(len(expected)-len(wire))
            if not chunk:
                self.log.seek(0)
                raise ValueError(f'early peer EOF after {len(wire)} bytes: {self.log.read()[-1700:]!r}')
            wire.extend(chunk)
        require(wire == expected, 'native frame differs from independent Noise computation')
        return bytes(wire)

    def send(self, wire):
        cuts = []
        # Exercise partial header and body delivery to each actual reader.
        for i in range(0, len(wire), 3):
            part = wire[i:i+3]
            self.socket.sendall(part)
            cuts.append(len(part))
        return cuts

    def finish(self):
        out, _ = self.child.communicate(timeout=120)
        self.log.seek(0)
        trace = self.log.read().decode()
        require(self.child.returncode == 0, f'guest exit {self.child.returncode}, trace {trace[-1700:]}')
        require(self.socket.recv(1) == b'', 'unexpected trailing packet')
        counts = {}
        for call in ('sendto', 'recvfrom'):
            rows = re.findall(rf'^\d+ {call}\((\d+),[^\n]*?\) = (-?\d+)', trace, re.M)
            require(rows and all(int(fd) == self.fd for fd, _ in rows), f'{call} used another socket')
            counts[call] = sum(max(0, int(count)) for _, count in rows)
        return out, counts


def session(stack, qemu, guest, worker, model, cpu, index, case):
    def seed(role):
        return digest(f'native paired session {case}/{index}/{role}'.encode())
    private, a, b, binding = (seed(r) for r in ('static', 'client', 'server', 'binding'))
    public = exchange(private, BASE)
    ck, h, first = flight(NAME, digest(digest(NAME+binding)+public), a, public)
    ck, _, second = flight(ck, h, b, exchange(a, BASE))
    t1, t2 = hkdf(ck, b'')
    # Use a closed control peer to cause the real cancellation poll to fire.
    # For the completed inference the worker polls the application descriptor.
    live, closed = socket.socketpair()
    stack.enter_context(live)
    closed.close()
    completed = case == 'model-answer'
    valid = index == 0 or completed
    body = b'ZNR1'+(8).to_bytes(4, 'big')+(b'What is 2 + 2?' if valid else b'\xff')
    expected_status = 0 if completed else (2 if valid else 1)
    request = b'\x01'+bytes(8)+body
    response = client_record(expected_status) + (b'2 + 2 = 4.' if completed else b'')
    req = ChaCha20Poly1305(t1).encrypt(bytes(12), request, b'')
    resp = ChaCha20Poly1305(t2).encrypt(bytes(12), response, b'')
    server = Peer(stack, qemu, worker, cpu,
        lambda fd: struct.pack('<QQ',model.fileno(),fd)+private+public+binding+b
                   + struct.pack('<Q',fd if completed else live.fileno()), (model.fileno(),live.fileno()))
    client = Peer(stack, qemu, guest, cpu,
        lambda fd: a+public+binding+struct.pack('<QQ',fd,len(body))+body)
    return {'client':client,'server':server,'first':frame(first),'second':frame(second),
            'request':frame(req),'response':frame(resp),'receipt':frame(digest(resp)),
            'record':response,'status':expected_status}


def schedule(qemu, guest, workers, model, cpu, case):
    with ExitStack() as stack:
        sessions = [session(stack, qemu, guest, workers[name], model, cpu, i, case)
                    for i, name in enumerate(PROFILES)]
        observations = []
        def relay(field, origin, target, order, crossed=False):
            emitted = []
            for index, peer in enumerate(sessions):
                wire = peer[origin].transfer(peer[field])
                observations.append({'read': PROFILES[index], 'phase': field, 'frame': wire.hex()})
                emitted.append(wire)
            for index in order:
                source = 1-index if crossed else index
                cuts = sessions[index][target].send(emitted[source])
                observations.append({'deliver_to': PROFILES[index], 'phase': field,
                                     'from': PROFILES[source], 'write_sizes': cuts})
        relay('first','client','server',[1,0])
        relay('second','server','client',[0,1])
        relay('request','client','server',[1,0])
        relay('response','server','client',[0,1],case=='cross-response')
        if case == 'cross-response':
            for profile, peer in zip(PROFILES, sessions):
                peer['server'].socket.shutdown(socket.SHUT_WR)
                observations.append({'eof_to_service': profile})
        else:
            relay('receipt','client','server',[1,0],case=='cross-receipt')
        answer = {}
        for name,s in zip(PROFILES,sessions):
            out, client_io = s['client'].finish()
            outcome, server_io = s['server'].finish()
            if case == 'cross-response':
                require(len(out)==24 and out[:2]==b'\x01\x01','crossed response should fail client authentication')
                require(outcome==b'\x03','service should see EOF waiting for receipt')
            else:
                require(len(out)==24+len(s['record']) and out[0]==0 and out[8]==s['status']
                        and int.from_bytes(out[16:24],'little')==len(s['record']) and out[24:]==s['record'],
                        'wrong private status, request ID or response body')
                require(outcome==(b'\x04' if case=='cross-receipt' else b'\xff'), 'wrong native receipt verdict')
            expected_q = len(s['first'])+len(s['request'])+(0 if case=='cross-response' else 36)
            expected_r = len(s['second'])+len(s['response'])
            require(client_io=={'sendto':expected_q,'recvfrom':expected_r}
                    and server_io=={'sendto':expected_r,'recvfrom':expected_q},'wrong endpoint byte counts')
            answer[name] = {'client_private_status':None if case=='cross-response' else s['status'],
                            'client_authentication_error':case=='cross-response','service_verdict':outcome.hex(),
                            'private_response_hex':None if case=='cross-response' else out[24:].hex(),
                            'client_socket_bytes':client_io,'service_socket_bytes':server_io,
                            'frame_sha256':{k:digest(s[k]).hex() for k in ('first','second','request','response','receipt')
                                            if k!='receipt' or case!='cross-response'}}
        return {'peers': answer, 'relay': observations}


def run(args):
    services = dict(zip(PROFILES,(args.original,args.framed)))
    require(file_hash(args.client)==CLIENT and [file_hash(services[n]) for n in PROFILES]==list(IMAGES),
            'selected native images differ')
    require(args.weights.stat().st_size==1192099840 and file_hash(args.weights)==MODEL, 'wrong model')
    with tempfile.TemporaryDirectory() as directory, args.weights.open('rb') as model:
        client, servers = build(Path(directory),args.client,services,args.clang,args.lld)
        schedules = {cpu:{case:schedule(args.qemu,client,servers,model,cpu,case)
                         for case in (('model-answer',) if args.model_answer else ('honest','cross-response','cross-receipt'))}
                     for cpu in (('max',) if args.model_answer else ('max','cortex-a53'))}
    files = [HERE/name for name in (
        'check_interleaved_peers.py', 'paired_client_request.S', 'paired_worker.S', 'encrypted_chat_fixture.S',
        'second_flight_ingress_vectors.py', 'client_second_vectors.py', 'client_second_socket.S',
        'second_flight_ingress_runtime.S', 'accepted-socket-layout.json', 'layout.json', 'finished-channel-layout.json',
        'responder-owner-client-layout.json', 'framed-responder-owner-evidence.json', 'service_receipt_vectors.py',
        'responder_owner_vectors.py', 'embedding_vectors.py', 'check_decoder.py', 'kv_lifetime_machine.py')]
    files.extend(STATIC/name for name in (
        'responder-initial-layout.json', 'client_initiate_record_vectors.S', 'check_integration.py',
        'check_reader_shared_vectors.py', 'check_primitive_vectors.py'))
    tools = {label: file_hash(Path(shutil.which(value) or value))
             for label, value in [('clang', args.clang), ('lld', args.lld), ('qemu', args.qemu)]}
    return {'client_sha256':CLIENT,'service_sha256':dict(zip(PROFILES,IMAGES)),'model_sha256':MODEL,
            'schedules':schedules, 'tools_sha256':tools,
            'input_sha256':{str(path.relative_to(ROOT)):file_hash(path) for path in files},
            'cleanup_observations':[hex(pc) for pc in EXITS]}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ('client','original','framed','weights'): parser.add_argument(arg,type=Path)
    for arg,default in [('clang','clang'),('lld','ld.lld'),('qemu','qemu-aarch64')]:
        parser.add_argument('--'+arg,default=default)
    parser.add_argument('--model-answer',action='store_true',help='run the two full eight-token inferences')
    print(json.dumps(run(parser.parse_args()),indent=2,sort_keys=True))
