import hashlib
import json
import lzma
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from relay_response_prefix import Exchange, ParentRelay
from replay_session import read_frames


HERE = Path(__file__).resolve().parent
GENUINE = HERE/'dispatcher-genuine-absolute-wait-fixture'


class Tests(unittest.TestCase):
    def test_public_deadline_on_two_historical_genuine_prompts(self):
        # Fixed public predicate, using only the first completed forwarding call.
        sessions = [HERE/'cut-query-real-210-fixture', HERE/'private-input-real-fixture']
        profiles = []
        prompts = []
        first_returns = []
        threshold = 15_000_000
        for session in sessions:
            summary = json.loads((session/'summary.json').read_bytes())
            image = json.loads((session/'image-replay.json').read_bytes())
            checkpoint = summary['readiness']
            origin = summary['checkpoint_clock_origin_ns']
            self.assertEqual(origin, checkpoint['start_ns'])
            self.assertEqual(checkpoint['deadline_ns'] - origin, 210_000_000_000)
            self.assertGreater(checkpoint['observed_ns'] - origin, threshold)
            profiles.append((summary['client_sha256'], summary['policy_sha256'],
                             image['architecture'], image['image_sha256'], image['pcrs']))
            prompts.append(summary['prompt'])
            ex = Exchange(session)
            first_returns.append(ex.clocks[1])
            self.assertGreaterEqual(ex.at(stop_ns=threshold)['after_samples'], 2)
        self.assertEqual(profiles[0], profiles[1])
        self.assertNotEqual(prompts[0], prompts[1])
        self.assertEqual(first_returns, [13_084_512, 13_428_963])

    def test_every_real_observer_sample(self):
        for name in ('dispatcher-genuine-absolute-wait-fixture','dispatcher-cover-absolute-wait-fixture',
                     'separate-deadlines-half-close-fixture'):
            with self.subTest(name=name):
                session = HERE/name
                ex = Exchange(session)
                frames = read_frames((session/'public-frames.bin').read_bytes())
                self.assertEqual(hashlib.sha256(frames['response']).digest(), frames['receipt'])
                self.assertEqual([len(frames[p])+4 for p in ('response','receipt')], [50,36])
                for sampled in range(len(ex.clocks) + 1):
                    view = ex.at(after_samples=sampled)
                    self.assertEqual(view['endpoint_acceptance'], 'unobserved')
                    for phase in ('response','receipt'):
                        body = frames[phase]
                        wire = len(body).to_bytes(4,'big') + body
                        for method in ('recv','send'):
                            leg = view[phase][method]
                            lo, hi = leg['local_count_interval']
                            self.assertLessEqual(lo, hi)
                            self.assertLessEqual(hi, len(wire))
                            self.assertEqual(bytes.fromhex(leg['returned_wire_hex']), wire[:lo])
                        if view[phase]['send']['local_count_interval'][1]:
                            self.assertEqual(view[phase]['recv']['local_count_interval'], [len(wire)]*2)
                    if view['receipt']['recv']['local_count_interval'][1]:
                        self.assertEqual(view['response']['send']['local_count_interval'], [50,50])
                self.assertEqual(view['receipt']['send']['local_count_interval'], [36,36])
                self.assertEqual(view['receipt']['send']['socket'], 'upstream_relay')
                self.assertEqual(view['response']['send']['socket'], 'client_loopback')
                if name == 'separate-deadlines-half-close-fixture':
                    # This run has a complete local receipt send but a separately
                    # recorded zero onward receipt extent at the VSOCK relay.
                    self.assertEqual(json.loads((session/'result.json').read_bytes())['forwarded_receipt_bytes'], 0)
                for i, tick in enumerate(ex.clocks):
                    if i+1 == len(ex.clocks) or tick < ex.clocks[i+1]:
                        self.assertEqual(ex.at(stop_ns=tick), ex.at(after_samples=i+1))

    def test_short_pending_send_and_ordered_tied_samples(self):
        original = Exchange(GENUINE)
        from observer_tcp_returns import CLIENT, RELAY, DOMAIN, add_bytes
        frames = read_frames((GENUINE/'public-frames.bin').read_bytes())
        first = original.transfers['response'][2]
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp)
            (archive/'public-frames.bin').symlink_to(GENUINE/'public-frames.bin')
            pending = []
            for split in (1, 2):
                calls = [row.copy() for row in original.calls]
                leg, method, demand, _, begin, end = calls[first]
                calls[first:first+1] = [[leg, method, demand, split, begin, end],
                                        [leg, method, demand-split, demand-split, end, end]]
                # Recommit both valid TCP segmentations to the original bytes.
                up, down = bytearray(), bytearray()
                for i, body in enumerate(frames.values()):
                    (down if i % 2 else up).extend(len(body).to_bytes(4,'big') + body)
                streams = {(CLIENT,'recv'):bytes(up),(RELAY,'send'):bytes(up),
                           (RELAY,'recv'):bytes(down),(CLIENT,'send'):bytes(down)}
                digest = hashlib.sha256(DOMAIN)
                for leg,method,demand,n,begin,end in calls:
                    wire = streams[leg,method]
                    add_bytes(digest,leg,method,demand,wire[:n],begin,end)
                    streams[leg,method] = wire[n:]
                (archive/'socket-returns.json').write_text(json.dumps(
                    dict(calls=calls, calls_and_public_bytes_sha256=digest.hexdigest())))
                ex = Exchange(archive)
                pending.append(ex.at(after_samples=2*first + 1))
                self.assertEqual(pending[-1]['response']['send']['local_count_interval'], [0,50])
                self.assertEqual(pending[-1]['receipt']['recv']['returned_wire_hex'], '')
                self.assertEqual(ex.at(after_samples=2*first+2)['response']['send']['local_count_interval'], [split]*2)
                self.assertEqual(ex.at(after_samples=2*first+3)['response']['send']['local_count_interval'], [split,50])
                self.assertEqual(ex.at(stop_ns=calls[first][5])['response']['send']['local_count_interval'], [50,50])
            self.assertEqual(pending[0], pending[1])

    def test_reject_unbound_frames_calls_and_cuts(self):
        with tempfile.TemporaryDirectory() as tmp:
            session = Path(tmp)
            data = (GENUINE/'public-frames.bin').read_bytes()
            response = data[-82:-36]
            frames = session/'public-frames.bin'
            calls = session/'socket-returns.json'
            original = (GENUINE/'socket-returns.json').read_bytes()
            calls.write_bytes(original)
            frames.write_bytes(data[:-32] + hashlib.sha256(data[-86:-36]).digest())
            with self.assertRaisesRegex(ValueError, 'wrong receipt'):
                Exchange(session)
            other = response[:-1] + bytes([response[-1] ^ 1])
            frames.write_bytes(data[:-82] + other + data[-36:-32] + hashlib.sha256(other).digest())
            with self.assertRaisesRegex(ValueError, 'commitment'):
                Exchange(session)
            frames.write_bytes(data)
            trace = json.loads(original)
            trace['calls'][0][-1] += 1
            calls.write_text(json.dumps(trace))
            with self.assertRaisesRegex(ValueError, 'commitment'):
                Exchange(session)
            calls.write_bytes(original)
            exchange = Exchange(session)
            for args in ({},dict(stop_ns=-1),dict(after_samples=True),
                         dict(after_samples=len(exchange.clocks)+1),dict(after_samples=1,stop_ns=0)):
                with self.assertRaises(ValueError):
                    exchange.at(**args)


class ParentRelayTests(unittest.TestCase):
    def load(self, session):
        # The portable unit test exercises the raw trace and route. The
        # external signed verifier and Verus build are exercised by the CLI.
        policy = session/'policy.json'
        pin = hashlib.sha256(policy.read_bytes()).hexdigest()
        with patch('relay_response_prefix.module_tools'), patch('relay_response_prefix.signed_module',
                return_value='verified-module'), patch('relay_response_prefix.subprocess.check_output',
                return_value=b'{"max_request_bytes":1052,"max_response_bytes":16}'):
            return ParentRelay(session, policy, pin)

    def test_every_direction_cut_and_real_terminal_extent(self):
        for name, extent in [('timed-poll-cut-fixture',35),('separate-deadlines-half-close-fixture',0)]:
            session = HERE/name
            relay = self.load(session)
            frames = read_frames((session/'public-frames.bin').read_bytes())
            for direction, phase, k in [('client-to-service','receipt',extent),('service-to-client','response',50)]:
                body = frames[phase]
                wire = len(body).to_bytes(4,'big') + body
                previous = {op:b'' for op in ('recvfrom','sendto')}
                for i in range(len(relay.calls[direction])+1):
                    view = relay.at(client_to_service_calls=i if phase == 'receipt' else 0,
                                    service_to_client_calls=i if phase == 'response' else 0)
                    observed = {op:bytes.fromhex(view['directions'][direction][op]['returned_wire_hex'])
                                for op in previous}
                    self.assertTrue(observed['recvfrom'].startswith(observed['sendto']))
                    for op in observed:
                        self.assertTrue(wire.startswith(observed[op]) and observed[op].startswith(previous[op]))
                        if i and relay.calls[direction][i-1][0] != op:
                            self.assertEqual(observed[op], previous[op])
                    previous = observed
                self.assertEqual(previous, {op:wire[:k] for op in previous})
            self.assertEqual(relay.after_exit(), dict(receipt_read_upper_bound_bytes=extent,
                                                     server_confirmation='excluded'))
            self.assertNotIn('server_confirmation', view)
            for invalid in [-1, True, len(relay.calls['client-to-service'])+1]:
                with self.assertRaisesRegex(ValueError, 'cut'):
                    relay.at(client_to_service_calls=invalid, service_to_client_calls=0)

    def test_full_forward_does_not_establish_confirmation(self):
        source = HERE/'timed-poll-cut-fixture'
        with tempfile.TemporaryDirectory() as d:
            session = Path(d)
            for p in source.iterdir():
                (session/p.name).symlink_to(p)
            def replace(path, content):
                path.unlink()
                path.write_bytes(content)
            result = session/'result.json'
            run = json.loads(result.read_bytes())
            run['forwarded_receipt_bytes'] = 36
            replace(result, json.dumps(run).encode())
            with self.assertRaisesRegex(ValueError, 'relay bytes'):
                self.load(session)
            body = read_frames((session/'public-frames.bin').read_bytes())['receipt']
            child, = [p for p in session.glob('relay.trace.*.xz') if b'accept4(' not in lzma.decompress(p.read_bytes())]
            raw = lzma.decompress(child.read_bytes()).decode()
            lines = raw.splitlines()
            for i, line in enumerate(lines):
                if line.endswith(') = 35'):
                    lines[i] = line.replace('", ', f'\\x{body[-1]:02x}", ').replace(', 35,', ', 36,')[:-2]+'36'
            full = '\n'.join(lines)+'\n'
            replace(child, lzma.compress(full.encode()))
            relay = self.load(session)
            view = relay.at(client_to_service_calls=len(relay.calls['client-to-service']), service_to_client_calls=0)
            sent = view['directions']['client-to-service']['sendto']
            self.assertEqual(bytes.fromhex(sent['returned_wire_hex']), b'\0\0\0 '+body)
            self.assertEqual(view['endpoint_acceptance'], 'unobserved')
            self.assertEqual(relay.after_exit(), dict(receipt_read_upper_bound_bytes=36,
                                                     server_confirmation='unobserved'))
            # Corrupt both receive and send buffers identically, preserving
            # their agreement with each other but breaking the frame binding.
            wrong = full.replace(f'\\x{body[-1]:02x}",', f'\\x{body[-1]^1:02x}",')
            replace(child, lzma.compress(wrong.encode()))
            with self.assertRaisesRegex(ValueError, 'relay bytes'):
                self.load(session)
            replace(child, lzma.compress(full.encode()))
            run['launch']['EnclaveCID'] += 1
            replace(result, json.dumps(run).encode())
            with self.assertRaisesRegex(ValueError, 'different recorded launch'):
                self.load(session)
            replace(session/'launch.json', json.dumps(run['launch']).encode())
            run['running'][0]['EnclaveCID'] = run['launch']['EnclaveCID']
            replace(result, json.dumps(run).encode())
            with self.assertRaisesRegex(ValueError, 'expected one match'):
                self.load(session)


if __name__ == '__main__':
    unittest.main()
