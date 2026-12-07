"""Replay the forwarding observer's response/receipt TCP prefixes at a stopped sample.

--stop-ns is elapsed CLOCK_MONOTONIC time on the forwarding observer's own
clock, inclusive of all samples with that timestamp. --after-samples selects
a cut in its ordered log (one pre-call sample and one return sample per call),
including between samples with equal clocks. This requires a complete archive
for offline validation. Only wire bytes with completed returns enter the view.

Each count interval runs from bytes confirmed by completed local returns to
the largest count permitted by the current call's sampled demand. A received
prefix was read by the forwarding process. A sent prefix was accepted by its
local TCP socket. Remote endpoint reads, response authentication, client output
release and server receipt confirmation require their own evidence.

Optional parent-relay cuts count completed recvfrom/sendto calls (including
EOF) separately in each forwarding thread. No clock alignment or common global
cut is asserted. The raw relay archive is checked against the signed offer,
recorded launch and exact public wire bytes. The returned launch identifiers
describe offline attribution. Only the per-leg byte prefixes are stopped
transfer observations. --after-parent-exit adds a separate offline conclusion
from the completed archive, including both relay threads exiting. The module parser build requires
ZDR_VERUS. A caller providing a different offer-verifier digest must obtain it
independently of the archive.
"""
import argparse
from bisect import bisect_right
from datetime import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from commit_observer import send_indices
from development_profiles import PROFILES
from relay_extent import module_tools, signed_module, v3_transfers
from replay_session import VERIFIER, packets, read_frames


class Exchange:
    def __init__(self, session):
        frames = read_frames((session/'public-frames.bin').read_bytes())
        archive = json.loads((session/'socket-returns.json').read_bytes())
        release = str(Path(__file__).resolve().parents[2] / 'tee/release')
        sys.path.insert(0, release)
        try:
            from observer_tcp_returns import replay
        finally:
            sys.path.remove(release)
        trace = replay(archive, packets(frames))
        self.clocks = [stamp for pair in trace['observer_monotonic_brackets_ns'] for stamp in pair]
        self.transfers = {}
        for phase in trace['phases']:
            name = phase['phase']
            if name not in ('response', 'receipt'):
                continue
            body = frames[name]
            wire = len(body).to_bytes(4, 'big') + body
            first_send, last_send = send_indices(trace, name)
            first_recv = first_send - len(phase['header_recv_returns']) - len(phase['payload_recv_returns'])
            self.transfers[name] = (wire, first_recv, first_send, last_send + 1)
        self.calls = archive['calls']

    def at(self, *, stop_ns=None, after_samples=None):
        if (stop_ns is None) == (after_samples is None):
            raise ValueError("select exactly one time or sample cut")
        if stop_ns is not None:
            if type(stop_ns) is not int or stop_ns < 0:
                raise ValueError("invalid observer clock cut")
            after_samples = bisect_right(self.clocks, stop_ns)
        if type(after_samples) is not int or not 0 <= after_samples <= len(self.clocks):
            raise ValueError("invalid observer sample cut")
        returned, has_entry = divmod(after_samples, 2)
        result = {}
        for name, (wire, first_recv, first_send, end) in self.transfers.items():
            legs = {}
            for action, first, limit in (('recv', first_recv, first_send), ('send', first_send, end)):
                count = sum(call[3] for call in self.calls[first:min(returned,limit)])
                # The eventual return count, latency and bytes are still hidden
                # at a pre-return cut. The requested size was already sampled.
                demand = self.calls[returned][2] if has_entry and first <= returned < limit else 0
                legs[action] = dict(socket=self.calls[first][0], returned_wire_hex=wire[:count].hex(),
                                    local_count_interval=[count, count + demand])
            result[name] = legs
        return dict(observer='trusted_forwarding_process', after_samples=after_samples,
                    endpoint_acceptance='unobserved', **result)


class ParentRelay:
    def __init__(self, session, verifier, verifier_sha256=VERIFIER):
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            self._load(session, verifier, verifier_sha256, work, module_tools(work))

    def _load(self, session, verifier, pin, work, tools):
        frames = read_frames((session/'public-frames.bin').read_bytes())
        policy = session/'policy.json'
        summary = json.loads((session/'summary.json').read_bytes())
        run = json.loads((session/'result.json').read_bytes())
        launch = run['launch']
        launch_record = session/'launch.json'
        if launch_record.exists() and launch != json.loads(launch_record.read_bytes()):
            raise ValueError("different recorded launch")
        policy_hash = hashlib.sha256(policy.read_bytes()).hexdigest()
        if (summary['policy_sha256'] != policy_hash or not any(
                p.policy == policy_hash and p.client == summary['client_sha256'] for p in PROFILES)
                or hashlib.sha256(verifier.read_bytes()).hexdigest() != pin):
            raise ValueError("unexpected policy, client or offer verifier")
        live, = run['running']
        pcr = json.loads(policy.read_bytes())
        self.cid = launch['EnclaveCID']
        if (type(self.cid) is not int or not 3 <= self.cid < 2**32-1
                or any(live[k] != v for k, v in launch.items()) or live['State'] != 'RUNNING'
                or live['Flags'] != 'NONE' or run['initial_enclaves'] or run['remaining_enclaves']
                or run['passed'] is not True or run['relay_exit'] != 0
                or any(live['Measurements'][k] != pcr[k.lower()] for k in ('PCR0','PCR1','PCR2'))):
            raise ValueError("different relay launch or measured policy")
        at = summary['offer_observed_at']
        start, end = (int(datetime.fromisoformat(run[k]).timestamp()) for k in ('started_utc','finished_utc'))
        if not start <= at <= summary['first_flight_observed_at'] <= end:
            raise ValueError("offer outside relay launch bracket")
        approval = json.loads(subprocess.check_output(
            [verifier, policy, frames['challenge'].hex(), str(at)], input=frames['offer']))
        if (approval['max_request_bytes'], approval['max_response_bytes']) != (1052, 16):
            raise ValueError("unexpected signed offer dimensions")
        self.module = signed_module(frames['offer'], launch, work, tools)
        extent = run.get('forwarded_receipt_bytes', 36)
        if type(extent) is not int or not 0 <= extent <= 36:
            raise ValueError("invalid declared receipt extent")
        self.calls = v3_transfers()(session, self.cid, extent)
        self.frames = {}
        for phase, direction, earlier in (
                ('response','service-to-client',('offer','second')),
                ('receipt','client-to-service',('challenge','first','request'))):
            body = frames[phase]
            self.frames[direction] = (phase, sum(4+len(frames[k]) for k in earlier),
                                      len(body).to_bytes(4,'big') + body)

    def at(self, *, client_to_service_calls, service_to_client_calls):
        result = {}
        for direction, cut in (('client-to-service',client_to_service_calls),
                               ('service-to-client',service_to_client_calls)):
            calls = self.calls[direction]
            if type(cut) is not int or not 0 <= cut <= len(calls):
                raise ValueError("invalid parent relay transfer-call cut")
            phase, before, wire = self.frames[direction]
            legs = {}
            sockets = ('TCP','VSOCK') if direction == 'client-to-service' else ('VSOCK','TCP')
            for op, sock in zip(('recvfrom','sendto'), sockets):
                count = max(0, sum(n for call, _, n in calls[:cut] if call == op) - before)
                legs[op] = dict(socket=sock, returned_wire_hex=wire[:count].hex())
            result[direction] = dict(after_calls=cut, phase=phase, **legs)
        return dict(signed_module=self.module, enclave_cid=self.cid, directions=result,
                    cut_order='independent_per_thread', endpoint_acceptance='unobserved')

    def after_exit(self):
        """Bound the final service read only after the validated parent has exited."""
        _, before, receipt = self.frames['client-to-service']
        count = sum(n for op, _, n in self.calls['client-to-service'] if op == 'sendto') - before
        # read_frames checked the digest and transfers checked each forwarded byte.
        # Even a complete, correct write permits a service read of zero bytes.
        possible = count == len(receipt)
        return dict(receipt_read_upper_bound_bytes=count,
                    server_confirmation='unobserved' if possible else 'excluded')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('session', type=Path)
    cut = cli.add_mutually_exclusive_group(required=True)
    cut.add_argument('--stop-ns', type=int)
    cut.add_argument('--after-samples', type=int)
    cli.add_argument('--client-to-service-after-calls', type=int)
    cli.add_argument('--service-to-client-after-calls', type=int)
    cli.add_argument('--offer-verifier', type=Path)
    cli.add_argument('--offer-verifier-sha256')
    cli.add_argument('--after-parent-exit', action='store_true',
                     help='include the offline receipt bound after both relay threads exit')
    args = cli.parse_args()
    options = (args.client_to_service_after_calls, args.service_to_client_after_calls, args.offer_verifier)
    selected = args.after_parent_exit or any(v is not None for v in (*options, args.offer_verifier_sha256))
    if selected and any(v is None for v in options):
        cli.error("parent relay replay requires both transfer-call cuts and --offer-verifier")
    result = Exchange(args.session).at(stop_ns=args.stop_ns, after_samples=args.after_samples)
    if selected:
        parent = ParentRelay(args.session, args.offer_verifier.resolve(), args.offer_verifier_sha256 or VERIFIER)
        result['vsock_parent_relay'] = parent.at(client_to_service_calls=options[0], service_to_client_calls=options[1])
        if args.after_parent_exit:
            result['after_parent_exit'] = parent.after_exit()
    print(json.dumps(result, indent=2))
