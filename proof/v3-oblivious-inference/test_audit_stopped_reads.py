import json
import select
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from audit_stopped_reads import DISPATCH_DELAY_NS, add_relay_returns, evaluate, first_difference, hangup_or_eof_before_gate, history, positive_before_receipt, projection, relay_return_by
from checkpoint_observer import PUBLICATION_DELAY_NS
from development_profiles import DISPATCH_COVER, DISPATCH_REAL


HERE = Path(__file__).resolve().parent


class Tests(unittest.TestCase):
    def test_real_archives(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base/'body').write_bytes('Прив'.encode())
            row = dict(case='private case', evaluated_body='body',
                       genuine=str(HERE/'dispatcher-real-counted-wait-fixture'),
                       cover=str(HERE/'dispatcher-cover-counted-wait-fixture'))
            plan = dict(stops_ns=[0, 190_000_000_000, 211_000_000_000], pairs=[row])
            result = evaluate(plan, base)
            self.assertEqual([x['empirical_joint_tv'] for x in result['stopped_read_projection']], ['0','1','1'])
            self.assertEqual(result['publication_delay_ns'], 0)
            for stop in result['stopped_read_projection']:
                self.assertEqual(stop['positive_before_receipt'], stop['positive_before_publication_gate'])
            self.assertNotIn('private case', json.dumps(result))
            self.assertNotIn('d09f', json.dumps(result))
            (base/'body').write_bytes(b'wrong')
            with self.assertRaises(ValueError):
                evaluate(plan, base)

    def test_relay_returns_align_to_observed_epoch_before_recipient(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base/'body').write_bytes('Прив'.encode())
            pairs = [dict(case='c', evaluated_body='body',
                          genuine=str(HERE/f'dispatcher-real-{family}-fixture'),
                          cover=str(HERE/f'dispatcher-cover-{family}-fixture'))
                     for family in ('counted-wait','writer-retirement','prebuffered','staged-publication')]
            plan = dict(stops_ns=[10_000_000, 15_000_000, 20_000_000], pairs=pairs)
            plain = evaluate(plan, base)
            observed = evaluate(dict(plan, include_relay_returns=True), base)
            self.assertNotIn('include_relay_returns', plain)
            self.assertTrue(observed['include_relay_returns'])
            self.assertEqual([r['empirical_joint_tv'] for r in plain['stopped_read_projection']], ['0']*3)
            for row, hits, tv in zip(observed['stopped_read_projection'], (0,1,4), ('0','1/4','1')):
                self.assertEqual(row['empirical_joint_tv'], tv)
                self.assertEqual(row['first_difference_pairs'], dict(public=hits, recipient=0, both=0))

            tested = evaluate(dict(plan, first_relay_return_by_ns=15_000_000), base)
            self.assertTrue(tested['include_relay_returns'])
            self.assertEqual(tested['first_relay_return_by_ns'], 15_000_000)
            for row, genuine in zip(tested['stopped_read_projection'], (0,1,1)):
                self.assertEqual(row['first_relay_return_by_threshold'],
                                 dict(genuine_hits=genuine, cover_hits=0,
                                      empirical_gap_lower='1/4' if genuine else '0'))
            for invalid in (None, False, -1, 1.5, '15'):
                with self.assertRaisesRegex(ValueError, 'threshold'):
                    evaluate(dict(plan, first_relay_return_by_ns=invalid), base)
            with self.assertRaisesRegex(ValueError, 'verified relay'):
                evaluate(dict(plan, first_relay_return_by_ns=15, include_relay_returns=False), base)

    def test_entries_precede_returns_on_the_historical_batch(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base/'body').write_bytes('Прив'.encode())
            pairs = [dict(case='c', evaluated_body='body',
                          genuine=str(HERE/f'dispatcher-real-{family}-fixture'),
                          cover=str(HERE/f'dispatcher-cover-{family}-fixture'))
                     for family in ('counted-wait','writer-retirement','prebuffered','staged-publication')]
            cuts = [10_000_000, 14_521_391, 14_521_392, 15_000_000, 20_000_000]
            plan = dict(pairs=pairs, stops_ns=cuts, first_relay_return_by_ns=15_000_000)
            prior = evaluate(plan, base)
            combined = evaluate(dict(plan, include_relay_entries=True), base)
            self.assertNotIn('include_relay_entries', prior)
            self.assertTrue(combined['include_relay_entries'])
            for i, (old, new) in enumerate(zip(prior['stopped_read_projection'], combined['stopped_read_projection'])):
                self.assertEqual(new['empirical_joint_tv'], ['0','0','1/4','1/4','1'][i])
                self.assertEqual(old['empirical_joint_tv'], ['0','0','0','1/4','1'][i])
                self.assertEqual(old['first_relay_return_by_threshold'], new['first_relay_return_by_threshold'])
            for invalid in (dict(include_relay_entries=1), dict(include_relay_entries=True, include_relay_returns=False)):
                with self.assertRaises(ValueError):
                    evaluate(dict(plan, **invalid), base)

    def test_pre_call_contains_no_return_count_and_preserves_relay_order(self):
        session = HERE/'dispatcher-real-counted-wait-fixture'
        report = json.loads((session/'summary.json').read_bytes())
        calls = json.loads((session/'socket-returns.json').read_bytes())['calls']
        first, second = calls[:2]
        _, samples = projection(session, False, 'Прив'.encode(), include_relay_entries=True)
        pending = history('case', samples, first[4])
        self.assertEqual(pending[-1]['public'][1]['relay_calls'], [['entry', *first[:3]]])
        self.assertFalse(relay_return_by(pending, first[5]))
        self.assertTrue(relay_return_by(history('case', samples, first[5]), first[5]))
        # Coalesce the observations into one tick to exercise the ordered
        # representation used when consecutive samples share a clock reading.
        sample = dict(public=['receipt',1], private=[])
        add_relay_returns(session, report, lambda tick: sample, include_entries=True)
        self.assertEqual(sample['public']['relay_calls'][:4],
                         [['entry', *first[:3]], ['return', *first[:4]],
                          ['entry', *second[:3]], ['return', *second[:4]]])
        self.assertEqual(sample['public']['receipt'], ['receipt',1])

    def test_relay_threshold_is_inclusive_and_public_only(self):
        public = dict(receipt=None, relay_returns=[['client_loopback','recv',4,4]])
        for recipient in ([], [['bytes',1,'00']], [['eof']]):
            samples = [(1, dict(public=['receipt',1], private=recipient)),
                       (2, dict(public=public, private=recipient))]
            for stop in (0,1,2,3):
                rows = history('case', samples, stop)
                for threshold in (0,1,2,3):
                    self.assertEqual(relay_return_by(rows, threshold), min(stop, threshold) >= 2)

    def test_relay_commitment_clock_and_tied_receipt(self):
        original = HERE/'dispatcher-real-counted-wait-fixture'
        report = json.loads((original/'summary.json').read_bytes())
        trace = json.loads((original/'socket-returns.json').read_bytes())
        start = report['readiness']['start_ns']
        first = trace['calls'][0]
        tick = first[-1]
        def collect(session, report):
            samples = {tick: dict(public=['receipt',1], private=[['bytes',1,'78']])}
            def at(stamp):
                return samples.setdefault(stamp-start, dict(public=None, private=[]))
            add_relay_returns(session, report, at)
            return sorted(samples.items())
        samples = collect(original, report)
        self.assertEqual(len(history('c', samples, tick-1)), 1)
        at_tick = history('c', samples, tick)
        self.assertEqual(at_tick[-1]['public'], [tick, dict(receipt=['receipt',1], relay_returns=[first[:4]])])
        self.assertEqual(at_tick[-1]['private'], [tick,[['bytes',1,'78']]])
        self.assertFalse(positive_before_receipt(at_tick))
        self.assertTrue(positive_before_receipt(at_tick, 1))
        for invalid in (dict(report,checkpoint_clock_origin_ns=start+1),
                        {k:v for k,v in report.items() if k != 'checkpoint_clock_origin_ns'}):
            with self.assertRaisesRegex(ValueError, 'same verified epoch clock'):
                collect(original, invalid)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/'public-frames.bin').symlink_to(original/'public-frames.bin')
            # A change to a valid-looking sample still breaks its binding to the archive.
            trace['calls'][0][-1] += 1
            (root/'socket-returns.json').write_text(json.dumps(trace))
            with self.assertRaisesRegex(ValueError, 'commitment'):
                collect(root, report)

    def test_fixed_coupling_and_optimal_overlap(self):
        def sample(path, cover, body, **flags):
            return (100, 0), [(1, dict(public=None, private=[path.name]))]

        with TemporaryDirectory() as tmp, patch('audit_stopped_reads.projection', sample):
            base = Path(tmp)
            (base/'body').write_bytes(b'body')
            pairs = [dict(case='one', genuine=a, cover=b, evaluated_body='body')
                     for a,b in [('a','b'), ('b','a'), ('b','a')]]
            late = evaluate(dict(stops_ns=[0,1], pairs=pairs), base)['stopped_read_projection']
            self.assertEqual((late[1]['empirical_joint_tv'], late[1]['supplied_pair_mismatch']), ('1/3', '1'))
            self.assertEqual(late[0]['empirical_joint_tv'], '0')
            # Retaining a different private input/strategy index precludes
            # matching trials that differ only in that known index.
            pairs[0]['case'] = 'two'
            result = evaluate(dict(stops_ns=[1], pairs=pairs), base)
            self.assertEqual(result['stopped_read_projection'][0]['empirical_joint_tv'], '1')

    def test_fixed_positive_before_receipt_test(self):
        def sample(path, cover, body, **flags):
            # One genuine trial has an early nonempty return, one a positive
            # count, and one ties the receipt. The first two cover samples tie
            # or follow their own receipt. A poll mask alone never qualifies.
            event = ['bytes', 1, '78'] if 'byte' in path.name else ['count_by_poll_entry', 1]
            public = ['receipt', 1]
            early = path.name.startswith('early')
            tied = path.name.startswith('tie')
            samples = [(1, dict(public=None, private=[['poll_by_read_entry', 1, 1]])),
                       (2, dict(public=public if tied else None, private=[event] if early or tied else [])),
                       (3, dict(public=None if tied else public, private=[])),
                       (4, dict(public=None, private=[event]))]
            return (100, 0), samples

        with TemporaryDirectory() as tmp, patch('audit_stopped_reads.projection', sample):
            base = Path(tmp)
            (base/'body').write_bytes(b'x')
            pairs = [dict(case='case', genuine=a, cover=b, evaluated_body='body') for a,b in
                     [('early-byte','tie-byte'), ('early-count','late-count'), ('tie-count','tie-count')]]
            results = evaluate(dict(stops_ns=[1,2,3,4], pairs=pairs), base)['stopped_read_projection']
            for row, expected in zip(results, [0,2,2,2]):
                self.assertEqual(row['positive_before_receipt'],
                                 dict(genuine_hits=expected, cover_hits=0, empirical_gap_lower='2/3' if expected else '0'))

    def test_gate_test_uses_only_stopped_history_and_excludes_boundary(self):
        for hit in (9,10,11,12,13):
            ticks = sorted({10,hit})
            samples = [(t, dict(public=['receipt', 1] if t == 10 else None,
                                private=[['count_by_poll_entry', 1]] if t == hit else [])) for t in ticks]
            for stop in (8,9,10,11,12,13):
                rows = history('private', samples, stop)
                self.assertEqual(positive_before_receipt(rows, 2), hit <= stop and hit < 12)
                self.assertEqual(positive_before_receipt(rows), hit <= stop and hit < 10)

    def test_hangup_and_eof_at_observed_ticks(self):
        for event in (['poll_by_read_entry', select.POLLHUP, 1],
                      ['poll_by_read_entry', select.POLLIN | select.POLLHUP, 1], ['eof']):
            for tick in (9,10,11,12,13):
                samples = [(t, dict(public=['receipt', 1] if t == 10 else None,
                                    private=[event] if t == tick else [])) for t in sorted({tick,10})]
                for stop in (8,9,10,11,12,13):
                    rows = history('case', samples, stop)
                    self.assertEqual(hangup_or_eof_before_gate(rows, 2), tick <= stop and tick < 12)
                    self.assertEqual(hangup_or_eof_before_gate(rows, 0), tick <= stop and tick < 10)
                    self.assertFalse(positive_before_receipt(rows, 2))
        # Count and POLLIN are known before this gate; HUP at the gate and
        # EOF at the later read return are both too late to count.
        samples = [(1, dict(public=['receipt',0], private=[['count_by_poll_entry',1]])),
                   (2, dict(public=None, private=[['poll_by_read_entry',select.POLLIN,1]])),
                   (3, dict(public=None, private=[['poll_by_read_entry',select.POLLHUP,1]])),
                   (4, dict(public=None, private=[['eof']]))]
        self.assertTrue(positive_before_receipt(history('case', samples, 4), 2))
        self.assertFalse(hangup_or_eof_before_gate(history('case', samples, 4), 2))

    def test_gate_metadata_and_mixed_profile_rejection(self):
        # Synthetic gate configuration over copied observations, only for
        # validation. The original counted-wait archives have no delay marker.
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base/'body').write_bytes('Прив'.encode())
            pair = dict(case='one', evaluated_body='body')
            old = dict(pair)
            for role, source_role in [('genuine','real'), ('cover','cover')]:
                source = HERE/f'dispatcher-{source_role}-counted-wait-fixture'
                (base/role).mkdir()
                old[role] = str(source)
                pair[role] = role
                report = json.loads((source/'summary.json').read_bytes())
                report['readiness'].update(publication_delay_ns=PUBLICATION_DELAY_NS,
                                           sender_pid=report['checkpoint_client_pid'], sender_inode=1, enrolled_inode=1)
                (base/role/'summary.json').write_text(json.dumps(report))
                if role == 'cover':
                    record = json.loads((source/'addressed-reference.json').read_bytes())
                    gate = report['readiness']['observed_ns'] + PUBLICATION_DELAY_NS
                    for field in ('client_success_seen_ns', 'private_send_return_ns', 'private_read_return_ns'):
                        record['events'][field] = max(record['events'][field], gate)
                    (base/role/'addressed-reference.json').write_text(json.dumps(record))
            def score(pairs):
                return evaluate(dict(stops_ns=[211_000_000_000], pairs=pairs), base)
            result = score([pair])
            self.assertEqual(result['publication_delay_ns'], PUBLICATION_DELAY_NS)
            row = result['stopped_read_projection'][0]
            self.assertEqual(row['positive_before_receipt']['empirical_gap_lower'], '0')
            self.assertEqual(row['positive_before_publication_gate'],
                             dict(genuine_hits=1, cover_hits=0, empirical_gap_lower='1'))
            self.assertEqual(row['hangup_or_eof_before_publication_gate'],
                             dict(genuine_hits=1, cover_hits=0, empirical_gap_lower='1'))
            for pairs in ([pair, old], [dict(pair, cover=old['cover'])]):
                with self.assertRaisesRegex(ValueError, "publication delay"):
                    score(pairs)
            path = base/'cover/addressed-reference.json'
            record = json.loads(path.read_bytes())
            stamp = json.loads((base/'cover/summary.json').read_bytes())['readiness']['observed_ns']
            record['events']['client_success_seen_ns'] = stamp + PUBLICATION_DELAY_NS - 1
            path.write_text(json.dumps(record))
            with self.assertRaisesRegex(ValueError, 'precedes configured publication gate'):
                score([pair])
            path = base/'genuine/summary.json'
            report = json.loads(path.read_bytes())
            report['readiness']['publication_delay_ns'] = 1
            path.write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, 'invalid dispatcher publication delay'):
                projection(base/'genuine', False, 'Прив'.encode())

    def test_first_difference_uses_observed_channels_and_preserves_ties(self):
        public = dict(public=['receipt', 1], private=[])
        private = dict(public=None, private=[['bytes', 1, '78']])
        both = dict(public=['receipt', 1], private=[['bytes', 1, '78']])
        empty = dict(public=None, private=[])
        self.assertIsNone(first_difference('a', [(1, empty)], 'a', [], 5))
        for left, right, channel in (
                ([(2, public)], [(3, public)], 'public'),
                ([(2, private)], [(3, private)], 'recipient'),
                ([(2, private)], [(2, public)], 'both'),
                ([(2, both)], [(2, public)], 'recipient')):
            self.assertIsNone(first_difference('a', left, 'a', right, 1))
            self.assertEqual(first_difference('a', left, 'a', right, 2), (2, channel))
        self.assertEqual(first_difference('a', [], 'b', [], 0), (0, 'recipient'))
        self.assertEqual(first_difference('a', [(0, public)], 'b', [], 0), (0, 'both'))

    def test_cumulative_first_differences_match_paired_mismatch(self):
        samples = {'none': [], 'public': [(2, dict(public=['receipt',1], private=[]))],
                   'recipient': [(3, dict(public=None, private=[['eof']]))],
                   'both': [(4, dict(public=['receipt',1], private=[['eof']]))]}
        with TemporaryDirectory() as tmp, patch('audit_stopped_reads.projection',
                side_effect=lambda path, cover, body, **kw: ((100,0), samples[path.name])):
            base = Path(tmp)
            (base/'body').write_bytes(b'x')
            pairs = [dict(case='one', evaluated_body='body', genuine=channel, cover='none')
                     for channel in samples]
            result = evaluate(dict(stops_ns=[0,2,3,4], pairs=pairs), base)
            for i, row in enumerate(result['stopped_read_projection']):
                expected = dict(public=int(i>=1), recipient=int(i>=2), both=int(i>=3))
                self.assertEqual(row['first_difference_pairs'], expected)
                self.assertEqual(row['supplied_pair_mismatch'], ('0','1/4','1/2','3/4')[i])

    def test_equal_view_marginals_with_swapped_retained_case(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base/'body').write_bytes(b'x')
            receipt = 5 + DISPATCH_DELAY_NS
            pairs = []
            for index, case in enumerate(('first', 'second')):
                pair = dict(case=case, evaluated_body='body')
                for role in ('genuine', 'cover'):
                    session = base / f'{case}-{role}'
                    session.mkdir()
                    pair[role] = session.name
                    # Both arms ultimately return x. At the chosen stop exactly
                    # one arm per case has returned it, with the roles reversed.
                    early = (role == 'genuine') == (index == 0)
                    data_end = receipt + (4 if early else 5)
                    rows = [
                        dict(count_start_ns=receipt+1, queued_before_wait=1, select_start_ns=receipt+2,
                             poll_mask=1, start_ns=receipt+3, end_ns=data_end, demand=1, data='78'),
                        dict(count_start_ns=receipt+6, queued_before_wait=0, select_start_ns=receipt+7,
                             poll_mask=16, start_ns=receipt+8, end_ns=receipt+9, demand=3, data=''),
                    ]
                    source = dict(answer='x', private_output_reads=rows)
                    summary = dict(client_sha256=DISPATCH_REAL if role == 'genuine' else DISPATCH_COVER,
                                   readiness=dict(start_ns=0, deadline_ns=5, observed_ns=receipt, bit=1))
                    if role == 'genuine':
                        summary.update(source)
                    else:
                        source.update(events={'private_read_return_ns': receipt})
                        (session/'addressed-reference.json').write_text(json.dumps(source))
                    (session/'summary.json').write_text(json.dumps(summary))
                pairs.append(pair)
            stops = [receipt+3, receipt+4]
            marginal = evaluate(dict(stops_ns=stops, pairs=[dict(p, case='pooled') for p in pairs]), base)
            joint = evaluate(dict(stops_ns=stops, pairs=pairs), base)
            self.assertEqual([r['empirical_joint_tv'] for r in marginal['stopped_read_projection']], ['0', '0'])
            self.assertEqual([r['empirical_joint_tv'] for r in joint['stopped_read_projection']], ['0', '1'])
            self.assertEqual(joint['stopped_read_projection'][1]['supplied_pair_mismatch'], '1')

    def test_role_specific_gates_on_historical_archives(self):
        body = 'Прив'.encode()
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            real = json.loads((HERE/'dispatcher-real-counted-wait-fixture/summary.json').read_bytes())
            cp = real['readiness']
            dispatch = cp['deadline_ns'] + DISPATCH_DELAY_NS
            row = real['private_output_reads'][0]
            self.assertLess(row['select_start_ns'], dispatch)
            # The genuine dispatcher can return bytes after its public target
            # while the independent receiver has yet to sample the datagram.
            self.assertLess(dispatch + 1, cp['observed_ns'])
            row.update(start_ns=dispatch, end_ns=dispatch + 1)
            (base/'summary.json').write_text(json.dumps(real))
            _, samples = projection(base, False, body)
            self.assertEqual(history('case', samples, dispatch + 1 - cp['start_ns'])[-1]['private'][1],
                             [['bytes', 1, 'd0']])
            row.update(start_ns=dispatch - 1)
            (base/'summary.json').write_text(json.dumps(real))
            with self.assertRaises(ValueError):
                projection(base, False, body)

            cover = HERE/'dispatcher-cover-forwarded-reader-fixture'
            (base/'summary.json').write_bytes((cover/'summary.json').read_bytes())
            source = json.loads((cover/'addressed-reference.json').read_bytes())
            pos = source['events']['private_read_return_ns']
            first = source['private_output_reads'][0]
            self.assertLess(first['select_start_ns'], pos)
            # Empty counts and pending polls are legitimate before delivery.
            # An already returned payload or a nonzero count there is not.
            (base/'addressed-reference.json').write_text(json.dumps(source))
            projection(base, True, body)
            for changes in (dict(start_ns=pos-1), dict(queued_before_wait=1)):
                original = first.copy()
                first.update(changes)
                (base/'addressed-reference.json').write_text(json.dumps(source))
                with self.assertRaises(ValueError):
                    projection(base, True, body)
                first.update(original)

    def test_stops_inside_count_poll_read_and_private_suffix(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            def fixture(role, delivered):
                rows = [dict(demand=1, data=delivered.hex(), count_start_ns=11, queued_before_wait=1,
                             select_start_ns=12, poll_mask=1, start_ns=13, end_ns=14),
                        dict(demand=3, data='', count_start_ns=15, queued_before_wait=0,
                             select_start_ns=16, poll_mask=16, start_ns=17, end_ns=18)]
                for row in rows:
                    for key in ('count_start_ns','select_start_ns','start_ns','end_ns'):
                        row[key] += DISPATCH_DELAY_NS
                summary = dict(client_sha256=DISPATCH_COVER if role else DISPATCH_REAL,
                               readiness=dict(start_ns=1, deadline_ns=5, observed_ns=12 + DISPATCH_DELAY_NS, bit=1))
                source = dict(private_output_reads=rows, answer=delivered.decode())
                if role:
                    source.update(reader_after_forward=True, events=dict(forwarded_ns=1,
                                  private_read_return_ns=12 + DISPATCH_DELAY_NS))
                    (base/'addressed-reference.json').write_text(json.dumps(source))
                else:
                    summary.update(source)
                (base/'summary.json').write_text(json.dumps(summary))
                return projection(base, role, delivered + b'unread suffix')[1]
            left, right = fixture(False, b'x'), fixture(True, b'y')
            self.assertEqual(history('case', left, DISPATCH_DELAY_NS+12), history('case', right, DISPATCH_DELAY_NS+12))
            self.assertNotEqual(history('case', left, DISPATCH_DELAY_NS+13), history('case', right, DISPATCH_DELAY_NS+13))
            tied = history('case', left, DISPATCH_DELAY_NS+11)[-1]
            self.assertEqual(tied['public'], [DISPATCH_DELAY_NS+11, ['receipt', 1]])
            self.assertEqual(tied['private'], [DISPATCH_DELAY_NS+11, [['count_by_poll_entry', 1]]])
            self.assertEqual(history('case', left, DISPATCH_DELAY_NS+17)[-1]['private'], [DISPATCH_DELAY_NS+17, [['eof']]])


if __name__ == '__main__':
    unittest.main()
