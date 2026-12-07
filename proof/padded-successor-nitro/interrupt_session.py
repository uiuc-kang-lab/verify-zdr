"""Check a graceful response interruption through two existing successor enclave CIDs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'padded-client-successor'))
import dev_session as dev
from restore import ELF_SIZE

obs = dev.observer
padded = dev.padded
EIF_SHA = '946dd4e6adf90ebb4e44b9bfc454afc0524bf138a79234cbe44f03100d6c1047'
POLICY_SHA = 'cc98a25f355a1806504d2b34c2e4796ca3553629e2d2a29e5381f517ac676dfe'
FULL = 61474
CUTS = (3, 4, FULL - 1)


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def frame(source, index, deadline):
    header = obs._read_exact(source, 4, deadline)
    count = int.from_bytes(header, 'big')
    low, high = padded.WIDTHS[index]
    if not low <= count <= high:
        raise ValueError('invalid ' + padded.NAMES[index] + ' length')
    return header + obs._read_exact(source, count, deadline)


class Gates:
    def __init__(self, paired, deadline):
        self.ready = threading.Barrier(2 if paired else 1)
        self.checked = threading.Event()
        self.failed = threading.Event()
        self.lock = threading.Lock()
        self.events = []
        self.deadline = deadline

    def mark(self, role, event):
        with self.lock:
            self.events.append({'role': role, 'event': event, 'monotonic_ns': time.monotonic_ns()})

    def wait(self, role, interrupted):
        self.mark(role, 'full_response_ready')
        self.ready.wait(obs._remaining(self.deadline))
        if not interrupted:
            if not self.checked.wait(obs._remaining(self.deadline)) or self.failed.is_set():
                raise ValueError('interrupted outcome unavailable')

    def abort(self):
        self.failed.set()
        self.ready.abort()
        self.checked.set()


def worker(role, cid, cut, exe, policy_path, out, gates):
    deadline = gates.deadline
    interrupted = cut != FULL
    out.mkdir(mode=0o700)
    policy = policy_path.read_bytes()
    (out / 'policy.json').write_bytes(policy)
    log = dev.DevelopmentReturns()
    try:
        with socket.socket() as listener, (out/'client.stdout').open('xb') as stdout, (out/'client.stderr').open('xb') as stderr:
            listener.bind(('127.0.0.1', 0))
            listener.listen(1)
            addr = '127.0.0.1:' + str(listener.getsockname()[1])
            child = subprocess.Popen([exe, policy_path, addr, str(obs.PUBLIC_CASE['token_limit'])],
                                     stdin=subprocess.PIPE, stdout=stdout, stderr=stderr)
            try:
                with child.stdin:
                    child.stdin.write(obs.PUBLIC_CASE['prompt'].encode('ascii'))
                with obs._accept_child(listener, child, deadline) as tcp, dev.connect_guest(cid, deadline) as vsock:
                    local = dev.returns.ObservedSocket(tcp, dev.returns.CLIENT, log, deadline)
                    guest = dev.returns.ObservedSocket(vsock, 'guest_vsock', log, deadline)
                    with (out / 'public-frames.bin').open('xb') as stream:
                        for index in range(5):
                            src, dst = (guest, local) if index % 2 else (local, guest)
                            raw = frame(src, index, deadline)
                            stream.write(raw)
                            if index == 1:
                                offer_at = obs._unix_second()
                                padded.check_identity(policy, raw[4:])
                            if index == 2:
                                first_at = obs._unix_second()
                                if first_at < offer_at:
                                    raise ValueError('clock went backwards during client verification')
                            dst.sendall(raw)
                        response = frame(guest, 5, deadline)
                        stream.write(response)
                        gates.wait(role, interrupted)
                        gates.mark(role, 'release_response_prefix' if interrupted else 'release_complete_response')
                        prefix = response[:cut]
                        local.sendall(prefix)
                        (out / 'client-response-prefix.bin').write_bytes(prefix)
                        receipt = b''
                        if interrupted:
                            tcp.shutdown(socket.SHUT_WR)
                        else:
                            receipt = frame(local, 6, deadline)
                            if receipt[4:] != hashlib.sha256(response[4:]).digest():
                                raise ValueError('incorrect client receipt')
                            guest.sendall(receipt)
                            stream.write(receipt)
                        obs._expect_eof(local, deadline)
                        status = child.wait(timeout=obs._remaining(deadline))
                        # Exiting the VSOCK context closes the upstream after the client outcome.
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait()
                child.stdin.close()
        answer = (out / 'client.stdout').read_bytes()
        diagnostic = (out / 'client.stderr').read_bytes()
        expected = (1, b'', b'nitro-client: request failed\n') if interrupted else (
            0, obs.PUBLIC_CASE['completed_response'].encode('ascii'), b'')
        if (status, answer, diagnostic) != expected:
            raise ValueError('unexpected client exit, stdout or diagnostic')
        gates.mark(role, 'interrupted_outcome_checked' if interrupted else 'healthy_outcome_checked')
        if interrupted:
            gates.checked.set()
        save(out / 'socket-returns.json', log.archive())
        save(out / 'summary.json', {
            'role': role, 'enclave_cid': cid, 'interrupted': interrupted, 'cut': cut,
            'socket_clock_origin_ns': log.origin_ns,
            'response_wire_bytes': len(response), 'client_response_wire_bytes': len(prefix),
            'client_exit': status, 'client_stdout_bytes': len(answer), 'client_stderr_bytes': len(diagnostic),
            'client_receipt_wire_bytes': len(receipt), 'client_eof': True, 'client_write_half_closed': interrupted,
            'offer_observed_at': offer_at, 'first_flight_observed_at': first_at, 'client_sha256': dev.ELF_SHA,
            'eif_sha256': EIF_SHA, 'policy_sha256': POLICY_SHA})
    except BaseException:
        gates.abort()
        raise


def run(args):
    cids = [args.cid] if args.peer_cid is None else [args.cid, args.peer_cid]
    if (any(not 4 <= cid <= 2**32 - 2 for cid in cids) or len(set(cids)) != len(cids)
            or args.interrupted_role >= len(cids) or not math.isfinite(args.timeout) or args.timeout <= 0):
        raise ValueError('expected distinct valid CIDs, a selected worker and a positive finite timeout')
    with Path(args.eif).open('rb') as image:
        if hashlib.file_digest(image, 'sha256').hexdigest() != EIF_SHA:
            raise ValueError('unexpected EIF')
    client = padded.legacy_offer.read_bounded(args.client, ELF_SIZE)
    dev.check_client(client)
    policy = (HERE / 'policy.json').read_bytes()
    if hashlib.sha256(policy).hexdigest() != POLICY_SHA:
        raise ValueError('unexpected policy')
    args.output.mkdir(mode=0o700, exist_ok=False)
    gates = Gates(len(cids) == 2, time.monotonic() + args.timeout)
    with tempfile.TemporaryDirectory(prefix='nitro-graceful-cut-') as tmp, ThreadPoolExecutor(max_workers=len(cids)) as pool:
        exe, selected_policy = Path(tmp) / 'client', Path(tmp) / 'policy.json'
        exe.write_bytes(client)
        exe.chmod(0o500)
        selected_policy.write_bytes(policy)
        jobs = [pool.submit(worker, role, cid, args.cut if role == args.interrupted_role else FULL,
                            exe, selected_policy, args.output / f'worker-{role}', gates) for role, cid in enumerate(cids)]
        for job in jobs:
            job.result()
    report = {'cut': args.cut, 'interrupted_role': args.interrupted_role, 'events': gates.events}
    save(args.output / 'pair.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cid', type=int, required=True)
    parser.add_argument('--peer-cid', type=int)
    parser.add_argument('--interrupted-role', type=int, choices=(0, 1), default=0)
    parser.add_argument('--cut', type=int, choices=CUTS, required=True)
    parser.add_argument('--timeout', type=float, default=240)
    for name in ('client', 'eif', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(run(args), indent=2))
