"""Collect one padded reference exchange from the trusted client's own Linux host."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import platform
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / 'padded-client-successor'))
import dev_session
import restore as client_restore
from restore import check_client, ELF_SHA, ELF_SIZE

observer = dev_session.observer
padded = dev_session.padded
FORMAT = 'fv-zdr/successor-trusted-host-collection/v1'
ARM_POLICY_SHA = 'cc98a25f355a1806504d2b34c2e4796ca3553629e2d2a29e5381f517ac676dfe'

X86_POLICY_SHA = '65b02e2fa311490b41abb3e931f6b88a3454d1811166a981450e6c617fc27012'

# The original two-TCP-leg commitment applies unchanged. Its legacy maximum
# accounts for shorter frames. Isolate the padded count bound from other callers.
spec = importlib.util.spec_from_file_location('successor_tcp_returns', dev_session.returns.__file__)
tcp_returns = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tcp_returns)
tcp_returns.MAX_CALLS = 2 * padded.MAX_CAPTURE + 1


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def helper_sources_sha256():
    paths = [Path(module.__file__).resolve() for module in (
        dev_session, observer, tcp_returns, padded, padded.legacy_offer, client_restore)]
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in paths}


def collect(client, policy, relay_endpoint, output, timeout=240, service_arch='arm64'):
    if platform.system() != 'Linux' or platform.machine() != 'aarch64':
        raise ValueError('the retained client requires native ARM64 Linux')
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError('expected a positive, finite timeout')
    address = padded.legacy_offer.endpoint(relay_endpoint)
    client_data = padded.legacy_offer.read_bounded(Path(client), ELF_SIZE)
    check_client(client_data)
    policy_data = padded.legacy_offer.read_bounded(Path(policy), 675)
    policy_sha = {'arm64': ARM_POLICY_SHA, 'x86_64': X86_POLICY_SHA}[service_arch]
    if sha(policy_data) != policy_sha:
        raise ValueError('expected the retained successor policy')
    output = Path(output)
    output.mkdir(mode=0o700, exist_ok=False)
    (output / 'policy.json').write_bytes(policy_data)
    summary = {'purpose': 'trusted-host TCP collection', 'client_sha256': ELF_SHA,
               'policy_sha256': policy_sha, 'observed_payload_bytes': {}}
    started = datetime.now(timezone.utc)
    deadline = time.monotonic() + timeout
    log = tcp_returns.Log()
    with tempfile.TemporaryDirectory(prefix='successor-remote-client-') as temporary, socket.socket() as listener:
        private = Path(temporary)
        exe = private / 'client'
        exe.write_bytes(client_data)
        exe.chmod(0o500)
        policy_snapshot = private / 'policy.json'
        policy_snapshot.write_bytes(policy_data)
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        loopback = f'127.0.0.1:{listener.getsockname()[1]}'
        child = subprocess.Popen([exe, policy_snapshot, loopback, str(observer.PUBLIC_CASE['token_limit'])],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            with child.stdin:
                child.stdin.write(observer.PUBLIC_CASE['prompt'].encode('ascii'))
            with observer._accept_child(listener, child, deadline) as local:
                listener.close()
                with observer._connect_relay(address, deadline) as upstream:
                    peer = tcp_returns.ObservedSocket(local, tcp_returns.CLIENT, log, deadline)
                    relay = tcp_returns.ObservedSocket(upstream, tcp_returns.RELAY, log, deadline)
                    with (output / 'public-frames.bin').open('x+b') as capture:
                        dev_session.forward(peer, relay, deadline, policy_data, capture, summary)
                    observer._checked_answer(child, deadline)
                    observer._expect_eof(peer, deadline)
        finally:
            if child.poll() is None:
                child.kill()
            child.wait()
            child.stdin.close()
            child.stdout.close()
    ended = datetime.now(timezone.utc)
    if (ended < started or not int(started.timestamp()) <= summary['offer_observed_at']
            <= summary['first_flight_observed_at'] <= int(ended.timestamp())):
        raise ValueError('observer wall clock moved backwards across collection')
    summary.update(stage='complete', completed=True, reference_answer_matches=True, client_exit=0)
    write_json(output / 'summary.json', summary)
    write_json(output / 'time-window.json', {'start': started.isoformat(), 'end': ended.isoformat()})
    write_json(output / 'socket-returns.json', log.archive())
    collection = {
        'format': FORMAT, 'relay_endpoint': relay_endpoint, 'client_sha256': ELF_SHA, 'policy_sha256': policy_sha,
        'public_frames_sha256': sha((output / 'public-frames.bin').read_bytes()),
        'summary_sha256': sha((output / 'summary.json').read_bytes()),
        'time_window_sha256': sha((output / 'time-window.json').read_bytes()),
        'socket_returns_sha256': sha((output / 'socket-returns.json').read_bytes()),
        'public_case': dict(observer.PUBLIC_CASE), 'collector_sha256': sha(Path(__file__).read_bytes()),
        'helper_sources_sha256': helper_sources_sha256(),
    }
    write_json(output / 'collection.json', collection)
    return collection


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('client', 'policy', 'output'):
        parser.add_argument('--' + name, required=True, type=Path)
    parser.add_argument('--service-arch', choices=('arm64', 'x86_64'), default='arm64')
    parser.add_argument('--relay', required=True, help='selected remote TCP endpoint as HOST:PORT')
    parser.add_argument('--timeout', type=float, default=240)
    args = parser.parse_args()
    try:
        result = collect(args.client, args.policy, args.relay, args.output, args.timeout, args.service_arch)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f'{error}\n')
    print(json.dumps(result, indent=2, sort_keys=True))
