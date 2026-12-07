"""Run one unsigned development session through a loopback-to-VSOCK relay."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import socket
import subprocess
import sys
import tempfile
import time

from restore import check_client, ELF_SHA, HERE

sys.path.insert(0, str(HERE.parents[1] / 'tee/release'))
import observe_client_session as observer
import padded_qualification as padded
import observer_tcp_returns as returns


class DevelopmentReturns:
    """The TCP and VSOCK data calls completed by this one relay process."""
    format = 'fv-zdr/development-tcp-vsock-returns/v1'

    def __init__(self):
        self.origin_ns = time.monotonic_ns()
        self.rows = []
        self.digest = hashlib.sha256(self.format.encode('ascii') + b'\0')

    def elapsed_ns(self):
        return time.monotonic_ns() - self.origin_ns

    def returned(self, leg, method, demand, part, before_ns, after_ns):
        if len(self.rows) >= 2 * padded.MAX_CAPTURE + 1 or not 0 <= len(part) <= demand:
            raise ValueError('invalid or excessive development socket returns')
        # Keep the established two-leg byte encoding, with the upstream tag
        # identifying this collector's AF_VSOCK connection in its own domain.
        tag_leg = {'client_loopback': returns.CLIENT, 'guest_vsock': returns.RELAY}[leg]
        returns.add_bytes(self.digest, tag_leg, method, demand, part, before_ns, after_ns)
        self.rows.append([leg, method, demand, len(part), before_ns, after_ns])

    def archive(self):
        return {'format': self.format, 'calls': self.rows,
                'calls_and_public_bytes_sha256': self.digest.hexdigest()}


def client_policy(measurements, manifest):
    data = json.loads(measurements.read_bytes())
    if 'verification' in data:
        data = data['verification']['measurements']
    elif 'verified' in data:
        data = data['verified']['measurements']
    elif 'Measurements' in data:
        data = data['Measurements']
    policy = {'manifest': json.loads(manifest.read_bytes())}
    for name in ('PCR0', 'PCR1', 'PCR2'):
        digest = data[name]
        if not isinstance(digest, str) or not re.fullmatch('[0-9a-fA-F]{96}', digest) or int(digest, 16) == 0:
            raise ValueError(f'invalid development measurement {name}')
        policy[name.lower()] = digest.lower()
    return (json.dumps(policy, indent=2) + '\n').encode()


def connect_guest(cid, deadline):
    while True:
        stream = socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM)
        try:
            stream.settimeout(min(observer._remaining(deadline), 2))
            stream.connect((cid, 5000))
            return stream
        except OSError:
            stream.close()
            time.sleep(min(observer._remaining(deadline), 0.25))


def forward(peer, guest, deadline, policy, capture, report, *, request_forwarded=None):
    frames = []
    for index, (name, bounds) in enumerate(zip(padded.NAMES, padded.WIDTHS)):
        source, dest = (peer, guest) if index % 2 == 0 else (guest, peer)
        report['stage'] = 'read_' + name
        header = observer._read_exact(source, 4, deadline)
        size = int.from_bytes(header, 'big')
        if not bounds[0] <= size <= bounds[1]:
            raise ValueError(f'invalid padded {name} length {size}')
        body = observer._read_exact(source, size, deadline)
        capture.write(header + body)
        capture.flush()
        frames.append(body)
        report['observed_payload_bytes'][name] = size
        if name == 'offer':
            report['offer_observed_at'] = observer._unix_second()
            padded.check_identity(policy, body)
        if name == 'first':
            report['first_flight_observed_at'] = observer._unix_second()
            if report['first_flight_observed_at'] < report['offer_observed_at']:
                raise ValueError('observer clock moved backwards across client verification')
        if name == 'receipt':
            capture.seek(0)
            padded.check_frames(capture.read(), frames[0], frames[1])
        report['stage'] = 'forward_' + name
        dest.settimeout(observer._remaining(deadline))
        dest.sendall(header + body)
        if name == "request" and request_forwarded is not None:
            request_forwarded()
    report['receipt_matches_observed_response'] = True


def run(args):
    if not 4 <= args.cid <= 2**32 - 2 or not math.isfinite(args.timeout) or args.timeout <= 0:
        raise ValueError('require an enclave CID and a positive finite timeout')
    client_data = args.client.read_bytes()
    check_client(client_data)
    policy = client_policy(args.measurements, args.manifest)
    args.output.mkdir(mode=0o700, exist_ok=False)
    (args.output / 'policy.json').write_bytes(policy)
    report = {'purpose': 'unsigned development session', 'enclave_cid': args.cid,
              'client_sha256': ELF_SHA, 'policy_sha256': hashlib.sha256(policy).hexdigest(),
              'observed_payload_bytes': {}, 'completed': False, 'stage': 'start_client'}
    deadline = time.monotonic() + args.timeout
    trace = DevelopmentReturns() if getattr(args, 'trace_returns', False) else None
    try:
        with tempfile.TemporaryDirectory(prefix='dev-nitro-client-') as tmp, socket.socket() as listener:
            client = Path(tmp) / 'client'
            client.write_bytes(client_data)
            client.chmod(0o500)
            policy_path = Path(tmp) / 'policy.json'
            policy_path.write_bytes(policy)
            listener.bind(('127.0.0.1', 0))
            listener.listen(1)
            address = f'127.0.0.1:{listener.getsockname()[1]}'
            with (args.output / 'client.stderr').open('xb') as err:
                child = subprocess.Popen([client, policy_path, address, str(observer.PUBLIC_CASE['token_limit'])],
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
                try:
                    with child.stdin:
                        child.stdin.write(observer.PUBLIC_CASE['prompt'].encode('ascii'))
                    with observer._accept_child(listener, child, deadline) as peer:
                        listener.close()
                        report['stage'] = 'connect_guest'
                        with connect_guest(args.cid, deadline) as guest, (args.output / 'public-frames.bin').open('x+b') as capture:
                            local, upstream = peer, guest
                            if trace is not None:
                                local = returns.ObservedSocket(peer, returns.CLIENT, trace, deadline)
                                upstream = returns.ObservedSocket(guest, 'guest_vsock', trace, deadline)
                            forward(local, upstream, deadline, policy, capture, report)
                            report['stage'] = 'check_public_answer'
                            observer._checked_answer(child, deadline)
                            observer._expect_eof(local, deadline)
                            if trace is not None:
                                (args.output / 'socket-returns.json').write_text(json.dumps(trace.archive()) + '\n')
                    report.update(completed=True, stage='complete', reference_answer_matches=True, client_exit=0)
                finally:
                    if child.poll() is None:
                        child.kill()
                    child.wait()
                    child.stdin.close()
                    child.stdout.close()
        return report
    finally:
        (args.output / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cid', type=int, required=True)
    for flag in ('client', 'measurements', 'manifest', 'output'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--timeout', type=float, default=240)
    parser.add_argument('--trace-returns', action='store_true', help='record returned TCP and VSOCK data calls')
    args = parser.parse_args()
    try:
        print(json.dumps(run(args), indent=2))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        parser.exit(1, f'{error}\n')
