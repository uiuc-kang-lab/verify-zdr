"""Replay the selected encoder and project completed architectural store locations."""
from contextlib import ExitStack
import hashlib
import socket
import struct
import subprocess
import tempfile

from loopback import send_rows
from second_flight_ingress_vectors import receive
from tcp_reader import queued, tcp_pair, wait_for
from wire_vectors import Guest
import probe
import encoder_machine as machine

PROMPTS = (0, 1, 3, 4, 7, 8, 15, 16, 32, 33, 64, 65, 96, 97, 128, 129, 222, 223, 224, 16384)


def decide(binary, base, pc=0, successor=0, address=0, width=0):
    # The subprocess has only the named projected events for this invocation.
    return subprocess.check_output([binary, *map(str, (base, pc, successor, address, width))], text=True).strip()


def identify(debug):
    register = probe.register
    base = register(debug, 0)
    debug.stopped('s')
    probe.require(register(debug, 32) == machine.PREFIX + 4, 'prefix store did not retire')
    debug.stopped('s')
    if register(debug, 32) == machine.AFTER_COPY:
        return base, machine.PREFIX + 4, machine.AFTER_COPY, 0, 0
    probe.require(register(debug, 32) == 0x38edf0, 'unexpected nonempty edge')
    probe.resume_to(debug, machine.COPY)
    tails = {pc: width for _, _, pc, width in machine.CASES}
    # Arm all seven store PCs. The probe has no threshold chosen by the prompt.
    for pc in tails:
        debug.breakpoint(pc, True)
    debug.stopped('c')
    pc = register(debug, 32)
    probe.require(pc in tails, 'unexpected stop in original memcpy')
    for address in tails:
        debug.breakpoint(address, False)
    width = tails[pc]
    # For these PCs the machine proof checks the instruction's effective
    # address and full architectural width, including both lanes of a pair.
    address = register(debug, 5) - width
    debug.stopped('s')
    probe.require(register(debug, 32) == pc + 4, 'tail store did not retire')
    return base, pc, pc + 4, address, width


def capture(work, guest, qemu, cpu, prompt_size, decoder):
    prompt = b'x' * prompt_size
    prefix, (first, second, request, response, receipt) = probe.frames(prompt)
    with ExitStack() as stack:
        listener = stack.enter_context(socket.socket())
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        outgoing, peer = tcp_pair(stack, listener)
        fd = outgoing.fileno()
        source = stack.enter_context(tempfile.TemporaryFile())
        source.write(prefix + struct.pack('<QQ', fd, prompt_size) + prompt)
        source.seek(0)
        stem = work / f'{cpu}-{prompt_size}'
        remote = stem.with_suffix('.sock')
        logfile = stem.with_suffix('.log')
        err = stack.enter_context(logfile.open('wb'))
        child = subprocess.Popen([qemu, '-cpu', cpu, '-g', str(remote), '-strace', guest],
                                 pass_fds=(fd,), stdin=source, stdout=subprocess.PIPE, stderr=err, env={})
        def reap():
            if child.poll() is None:
                child.kill()
            child.wait()
            child.stdout.close()
        stack.callback(reap)
        outgoing.close()
        wait_for(remote.exists, 'QEMU control socket missing')
        ctl = stack.enter_context(socket.socket(socket.AF_UNIX))
        ctl.settimeout(20)
        wait_for(lambda: ctl.connect_ex(str(remote)) == 0, 'QEMU attach failed')
        debug = Guest(stack.enter_context(ctl.makefile('rwb')))
        probe.require('aarch64-core.xml' in debug.command('qXfer:features:read:target.xml:0,fff'), 'wrong guest')
        def handshake():
            probe.require(receive(peer, len(first)) == first, 'different first flight')
            peer.sendall(second)
        probe.resume_to(debug, machine.PREFIX, handshake)
        base, pc, successor, address, width = identify(debug)
        probe.require(queued(peer) == 0, 'peer had request bytes at the encoder cut')
        answer = decide(decoder, base, pc, successor, address, width)
        # Save the sealed prediction before allowing the first request write.
        predicted = bytes.fromhex(answer)
        probe.resume_to(debug, 0x384150)
        probe.require(queued(peer) == 0, 'request already queued before original header send')
        def application():
            wire = receive(peer, len(request))
            probe.require(wire[:4] == predicted and wire == request, 'different header or request ciphertext')
            peer.sendall(response)
            probe.require(receive(peer, len(receipt)) == receipt, 'different receipt')
        # The QEMU wrapper exits directly after checking the ordinary client's result.
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=1) as driver:
            end = driver.submit(debug.command, 'c')
            application()
            probe.require(end.result(timeout=20) == 'W00', 'fixture did not return')
        out = child.communicate(timeout=20)[0]
        probe.require(child.returncode == 0 and out == b'\x01' and peer.recv(1) == b'', 'wrong end state')
        calls = [k for k, n in send_rows(logfile.read_text(), fd) if k == n]
        probe.require(calls == [4, 48, 4, len(request) - 4, 4, 32], 'wrong transfer ledger')
        return {'projection': 'encoder zero branch' if width == 0 else 'completed terminal store',
                'site': hex(pc), 'successor': hex(successor), 'width': width, 'tail_minus_prefix': address - base if width else None,
                'earlier_relay_queued': 0, 'before_send_relay_queued': 0, 'predicted_header': answer,
                'request_sha256': hashlib.sha256(request).hexdigest()}
