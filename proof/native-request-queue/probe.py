"""Observe the ordinary client request wrapper and its separate IPv4 relay endpoint."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import hashlib
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
from types import FunctionType

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305


def require(ok, message):
    if not ok:
        raise ValueError(message)


def build(root, work, client, clang, lld):
    from second_flight_ingress_vectors import fixtures, build_linked_runner
    def wrapper(elf, directory, cc, ld, entries, source, selected):
        require(set(entries) == {'client_connect'}, 'different Ready fixture')
        start, end = source.index('connect_return:'), source.index('fill_random:')
        assembled = source[:start] + (Path(__file__).with_name('client.S')).read_text() + source[end:]
        return build_linked_runner(elf, directory, cc, ld, entries, assembled, selected)
    use = FunctionType(fixtures.__code__, dict(fixtures.__globals__, build_linked_runner=wrapper))
    guest, _ = use(client, {}, work, clang, lld, {'client': hashlib.sha256(client.read_bytes()).hexdigest()})
    return guest


def word(k):
    return hashlib.sha256(('fv-zdr public request queue fixture ' + k).encode()).digest()


def frames(prompt):
    from second_flight_ingress_vectors import BASE, NAME, digest, exchange, flight, hkdf
    init, secret, second_coin, binding = (word(k) for k in ('client', 'server', 'reply', 'binding'))
    remote = exchange(secret, BASE)
    ck, h, f = flight(NAME, digest(digest(NAME + binding) + remote), init, remote)
    ck2, _, s = flight(ck, h, second_coin, exchange(init, BASE))
    to_server, to_client = hkdf(ck2, b'')
    body = b'ZNR1' + struct.pack('>I', 1) + prompt
    seal = lambda k, msg: ChaCha20Poly1305(k).encrypt(bytes(12), msg, b'')
    request = seal(to_server, b'\x01' + bytes(8) + body)
    response = seal(to_client, b'\x02' + bytes(8) + b'\x00public')
    def frame(b):
        return len(b).to_bytes(4, 'big') + b
    return init+remote+binding, tuple(map(frame, (f, s, request, response, digest(response))))


def register(debug, n):
    raw = debug.command(f'p{n:x}')
    require(len(raw) == 16, 'unexpected AArch64 register width')
    return int.from_bytes(bytes.fromhex(raw), 'little')


def resume_to(debug, address, action=None):
    debug.breakpoint(address, True)
    try:
        if action is None:
            debug.stopped('c')
        else:
            with ThreadPoolExecutor(max_workers=1) as driver:
                executing = driver.submit(debug.stopped, 'c')
                action()
                executing.result(timeout=20)
        require(register(debug, 32) == address, 'different original program counter')
    finally:
        debug.breakpoint(address, False)


def decision(binary, consumed, queued, complete):
    # Only the approved bounds, measured relay counters, and explicit arrival premise reach this executable.
    run = subprocess.run([binary, '8', '16392', str(consumed), str(queued), str(int(complete))],
                         check=True, text=True, stdout=subprocess.PIPE)
    return run.stdout.strip()


def capture(work, guest, qemu, cpu, text_bytes, schedule, decider):
    from second_flight_ingress_vectors import receive
    from tcp_reader import tcp_pair, queued, wait_for
    from wire_vectors import Guest
    from loopback import send_rows
    prompt = b'x' * text_bytes
    prefix, (first, second, request, response, receipt) = frames(prompt)
    body_size = text_bytes + 8
    name = f'{cpu}-{text_bytes}-{schedule}'
    with ExitStack() as stack:
        listener = stack.enter_context(socket.socket())
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        outgoing, peer = tcp_pair(stack, listener)
        fd = outgoing.fileno()
        source = stack.enter_context(tempfile.TemporaryFile())
        source.write(prefix + struct.pack('<QQ', fd, text_bytes) + prompt)
        source.seek(0)
        remote = work / (name + '.sock')
        log = work / (name + '.log')
        observed = schedule != 'ordinary'
        debug_opts = ['-g', str(remote)] if observed else []
        err = stack.enter_context(log.open('wb'))
        child = subprocess.Popen([qemu, '-cpu', cpu, *debug_opts, '-strace', guest],
                                 env={}, stdin=source, stdout=subprocess.PIPE, stderr=err, pass_fds=(fd,))
        def reap():
            if child.poll() is None:
                child.kill()
            child.wait()
            child.stdout.close()
        stack.callback(reap)
        outgoing.close()
        def handshake():
            require(receive(peer, len(first)) == first, 'different native first flight')
            peer.sendall(second)
        def occupancy(expected):
            wait_for(lambda: queued(peer) == expected, 'TCP receive queue differs')
            return queued(peer)

        events = []
        consumed = 0
        if observed:
            wait_for(remote.exists, 'QEMU control socket did not open')
            control = stack.enter_context(socket.socket(socket.AF_UNIX))
            control.settimeout(20)
            def attach():
                require(child.poll() is None, 'QEMU stopped before observation: ' + log.read_text()[-500:])
                return control.connect_ex(str(remote)) == 0
            wait_for(attach, 'QEMU control socket did not accept')
            debug = Guest(stack.enter_context(control.makefile('rwb')))
            require('aarch64-core.xml' in debug.command('qXfer:features:read:target.xml:0,fff'),
                    'different guest architecture')
            for label, pc, reg, amount in (
                    ('encode_allocation', 0x38edd0, 0, body_size),
                    ('request_record_allocation', 0x38a06c, 0, body_size + 9),
                    ('ciphertext_allocation', 0x38a080, 0, body_size + 25),
                    ('before_header_send', 0x384150, 2, 4)):
                resume_to(debug, pc, handshake if label == 'encode_allocation' else None)
                require(register(debug, reg) == amount, 'different native size at ' + label)
                events.append(dict(site=label, client_size=amount, relay_queued=occupancy(0), relay_consumed=0))
            resume_to(debug, 0x384194)
            require(register(debug, 2) == len(request) - 4, 'different payload send size')
            events.append(dict(site='before_payload_send', client_size=body_size + 25,
                               relay_queued=occupancy(4), relay_consumed=0))
            require(receive(peer, 2) == bytes(2), 'different first two header bytes')
            consumed = 2
            current = occupancy(2)
            early_answer = decision(decider, consumed, current, False)
            require(early_answer == 'wait', 'the two-byte prefix was treated as a length')
            events.append(dict(site='two_bytes_read', relay_queued=current, relay_consumed=2,
                               counts_only=early_answer))
            def third(cut):
                value = receive(peer, 1)
                require(value == request[2:3], 'wrong third byte')
                events.append(dict(site=cut, relay_third=value[0]))
            if schedule == 'early':
                third('early_third')
                consumed += 1
            resume_to(debug, 0x3841b0)
            count = occupancy(len(request) - consumed)
            events.append(dict(site='after_payload_arrival', relay_queued=count, relay_consumed=consumed))
            if schedule == 'late':
                # Prediction uses the two relay counters and a separately established complete arrival.
                raw_count_answer = decision(decider, consumed, count, False)
                settled_answer = decision(decider, consumed, count, True)
                third('late_third')
                actual = str(events[-1]['relay_third'])
                require(settled_answer == actual and raw_count_answer in ('wait', actual),
                        'the relay counts gave a wrong third byte')
                events[-1].update(counts_only=raw_count_answer, complete_arrival=settled_answer)
                consumed += 1
        else:
            handshake()
        require(receive(peer, len(request) - consumed) == request[consumed:], 'different request ciphertext')
        peer.sendall(response)
        if observed:
            require(debug.command('c') == 'W00', 'client did not complete')
        require(receive(peer, len(receipt)) == receipt, 'different original receipt')
        out = child.communicate(timeout=20)[0]
        require(child.returncode == 0 and out == b'\x01' and peer.recv(1) == b'', 'wrong client return')
        writes = send_rows(log.read_text(), fd)
        require(writes == [(n, n) for n in (4, 48, 4, body_size + 25, 4, 32)],
                'different connected guest writes: ' + repr(writes))
        return dict(events=events, socket_writes=[list(pair) for pair in writes],
                    request_wire_sha256=hashlib.sha256(request).hexdigest())
