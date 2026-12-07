"""Protected offline audit of the empirical stopped receipt and counted-read projection.

The JSON plan contains stops_ns (integer offsets from epoch start) and a nonempty
pairs list. Each pair names genuine and cover session directories, a file of raw
evaluated_body bytes from the trusted private functionality, and a case label.
Use the same label only for trials with the same retained input and strategy.
Paths are relative to the plan. Supply independently verified, complete captures.
This accepts ordinary dispatcher session archives, not synthetic native controls.

Each supplied pair has equal mass. The auditor retains the case index and only
the private prefix returned by the stop. It reports aggregate distances locally.
Timestamps refer to recorded user-space samples. Counts are known by poll entry,
and poll results by read entry. Equal sample ticks form one cut. The archive
does not record in-syscall stops, read errors, or the rest of the public view.
The fixed positive-before-receipt test uses the count recorded by poll entry or
a nonempty read recorded at return, strictly before the local receipt sample.
The publication-gate test uses that receipt plus the configured public delay.
A missing delay selects the historical zero-delay comparison. Both frequency
differences lower-bound empirical joint TV within a single delay profile.
A separate test checks a recorded poll hangup (including POLLIN|POLLHUP) or
an EOF return before that same gate. It uses the poll-by-read-entry sample
and the EOF return sample, respectively. Each requested stop also reports counts
of supplied pairs whose first unequal tick differed on the public channel, the
recipient channel, or both. The plan shares one retained case within each pair.
Set include_relay_returns to true in the plan or pass --include-relay-returns
to include the forwarding observer's socket leg, operation, demand and count
at each recorded post-return sample. This requires the shared checkpoint clock
and a matching frame/return commitment. Returns at the same tick retain their
single-thread order. Receipt and recipient observations at that tick share a
cut, with no inferred cross-thread order. Forwarded contents and entry samples
are outside this projection. Set include_relay_entries (or --include-relay-entries)
to include the pre-call samples as well. Each pre-call sample carries the leg,
method and requested length. Only a return sample carries the actual count.
The forwarding observer's original call order is retained even at tied ticks.
No per-trial times, payloads or case labels are reported.
For a fixed public-only test, set first_relay_return_by_ns to a nonnegative
epoch-relative threshold before collecting trials. This enables verified relay
returns and tests whether any such completion has been observed by both the
chosen stop and the threshold (inclusive). It uses no recipient observations.
These are descriptive empirical distances, not deployment bounds.
"""
import argparse
from fractions import Fraction
import json
import select
import sys
from pathlib import Path

from checkpoint_observer import DISPATCH_DELAY_NS
from development_profiles import DISPATCH_COVER, DISPATCH_REAL
from dispatcher_reads import check as check_reads
from prefix_distance import history_key, law
from read_history_law import partial_gap_bound


def add_relay_returns(session, report, sample_at, *, include_entries=False):
    from replay_session import packets, read_frames

    origin = report.get('checkpoint_clock_origin_ns')
    if (type(origin) is not int or origin != report['readiness']['start_ns']
            or type(report.get('checkpoint_seconds')) is not int
            or report['readiness']['deadline_ns'] - origin != report['checkpoint_seconds'] * 10**9):
        raise ValueError("relay and recipient require the same verified epoch clock")
    release = str(Path(__file__).resolve().parents[2] / 'tee/release')
    sys.path.insert(0, release)
    try:
        from observer_tcp_returns import replay as replay_returns
    finally:
        sys.path.remove(release)
    trace = json.loads((session/'socket-returns.json').read_bytes())
    frames = read_frames((session/'public-frames.bin').read_bytes())
    replay_returns(trace, packets(frames))
    field = 'relay_calls' if include_entries else 'relay_returns'
    def observe(tick, event):
        sample = sample_at(origin + tick)
        if not isinstance(sample['public'], dict):
            sample['public'] = {'receipt': sample['public'], field: []}
        sample['public'][field].append(event)

    for leg, method, demand, count, before, after in trace['calls']:
        if include_entries:
            observe(before, ['entry', leg, method, demand])
            observe(after, ['return', leg, method, demand, count])
        else:
            observe(after, [leg, method, demand, count])


def projection(session, cover, body, *, include_relay_returns=False, include_relay_entries=False):
    report = json.loads((session / 'summary.json').read_bytes())
    if report['client_sha256'] != (DISPATCH_COVER if cover else DISPATCH_REAL):
        raise ValueError("different dispatcher capture role")
    cp = report['readiness']
    start, cutoff, receipt, bit = (cp[k] for k in ('start_ns', 'deadline_ns', 'observed_ns', 'bit'))
    if (any(type(n) is not int for n in (start, cutoff, receipt, bit))
            or not 0 <= start < cutoff or receipt < cutoff + DISPATCH_DELAY_NS or bit not in (0, 1)):
        raise ValueError("expected a qualified notification in a completed capture")
    delay = cp.get('publication_delay_ns', 0)
    if any(k in cp for k in ('publication_delay_ns','publication_poll_ns','publication_signal_ns')):
        from replay_session import checkpoint_result
        checkpoint_result(report, addressed=cover)
    from addressed_reference import read_addressed_report
    source = read_addressed_report(session / 'addressed-reference.json', cp) if cover else report
    rows = source['private_output_reads']
    delivered = (bytes.fromhex(source['answer_hex']) if 'answer_hex' in source
                 else source['answer'].encode())
    if len(body) > 1024 or not body.startswith(delivered) or (not bit and delivered):
        raise ValueError("recipient bytes differ from the allowed private prefix")
    # Native row replay enforces demands, byte cursor, empty final read,
    # cumulative queue counts, poll masks and the monotonic sample order.
    origin, gate = start, cutoff + DISPATCH_DELAY_NS
    if cover:
        from addressed_reference import DIRECT_JOINED_HANDOFF
        times = source['events']
        direct = 'joined_handoff' in source or 'joined_handoff' in cp
        if direct and (source.get('joined_handoff') != DIRECT_JOINED_HANDOFF
                       or cp.get('joined_handoff') != DIRECT_JOINED_HANDOFF):
            raise ValueError("different cover handoff profile")
        gate = times['slot_taken_ns' if direct else 'private_read_return_ns'] if bit else receipt
        if delay and bit:
            success = times.get('client_success_seen_ns')
            if type(success) is not int or not receipt + delay <= success <= gate:
                raise ValueError("cover delivery precedes configured publication gate")
        after_forward = source.get('reader_after_forward', False)
        if type(after_forward) is not bool or (not bit and not after_forward):
            raise ValueError("different cover reader enrollment")
        origin = times['forwarded_ns'] if after_forward else gate
        if type(gate) is not int or gate < receipt or type(origin) is not int or origin < start:
            raise ValueError("invalid cover reader or delivery timestamps")
    reads = check_reads(rows, delivered, origin, gate)
    if cover and after_forward and reads['final_writer_close_upper_ns'] < gate:
        raise ValueError("cover reader observed final hangup before its delivery gate")
    if 'queued_before_wait' not in reads or 'poll_masks' not in reads:
        raise ValueError("complete counted read observations required")
    samples = {}
    def at(stamp):
        tick = stamp - start
        return samples.setdefault(tick, dict(public=None, private=[]))
    at(receipt)['public'] = ['receipt', bit]
    cursor = 0
    for row in rows:
        at(row['count_start_ns'])['private'].append(['count_entry'])
        at(row['select_start_ns'])['private'].append(['count_by_poll_entry', row['queued_before_wait']])
        at(row['start_ns'])['private'].append(['poll_by_read_entry', row['poll_mask'], row['demand']])
        width = len(bytes.fromhex(row['data']))
        # Preserve read partition, EOF and exactly the authorized prefix at
        # this return. Never key a stopped history by the unread suffix.
        part = body[cursor:cursor + width].hex()
        at(row['end_ns'])['private'].append(['bytes', width, part] if width else ['eof'])
        cursor += width
    if include_relay_returns or include_relay_entries:
        add_relay_returns(session, report, at, include_entries=include_relay_entries)
    return (cutoff - start, delay), sorted(samples.items())


def history(case, samples, stop):
    rows = [dict(signal=None, public=None, private=['retained_case', case])]
    for tick, sample in samples:
        if tick > stop:
            break
        if sample['public'] is None and not sample['private']:
            continue
        rows.append(dict(signal=None, public=[tick, sample['public']] if sample['public'] else None,
                         private=[tick, sample['private']] if sample['private'] else None))
    return rows


def first_difference(left_case, left, right_case, right, stop):
    """Locate the first observable difference across both epoch-relative timelines."""
    a, b = dict(left), dict(right)
    ticks = set(a) | set(b)
    if left_case != right_case:
        ticks.add(0)
    empty = {'public': None, 'private': []}
    for tick in sorted(ticks):
        if tick > stop:
            break
        x, y = a.get(tick, empty), b.get(tick, empty)
        public = x['public'] != y['public']
        recipient = x['private'] != y['private'] or (tick == 0 and left_case != right_case)
        if public or recipient:
            return tick, 'both' if public and recipient else ('public' if public else 'recipient')
    return None


def before_gate_events(rows, delay_ns):
    """Yield observations known by the stop and strictly before the gate."""
    boundary = None
    for row in rows[1:]:  # The first row contains the retained case.
        if row['public'] is not None:
            tick, public = row['public']
            receipt = public['receipt'] if isinstance(public, dict) else public
            if receipt is not None and receipt[0] == 'receipt':
                boundary = tick + delay_ns
        if row['private'] is not None:
            if boundary is not None and row['private'][0] >= boundary:
                return
            yield from row['private'][1]


def positive_before_receipt(rows, delay_ns=0):
    return any(event[0] in ('count_by_poll_entry', 'bytes') and event[1] > 0
               for event in before_gate_events(rows, delay_ns))


def hangup_or_eof_before_gate(rows, delay_ns):
    return any(event[0] == 'eof' or (event[0] == 'poll_by_read_entry' and event[1] & select.POLLHUP)
               for event in before_gate_events(rows, delay_ns))


def relay_return_by(rows, threshold):
    for row in rows:
        if row['public'] is None:
            continue
        tick, event = row['public']
        if tick > threshold:
            return False
        if isinstance(event, dict) and (event.get('relay_returns') or
                any(call[0] == 'return' for call in event.get('relay_calls', ()))):
            return True
    return False


def evaluate(plan, base):
    stops, pairs = plan['stops_ns'], plan['pairs']
    if (not isinstance(stops, list) or not stops or any(type(t) is not int or t < 0 for t in stops)
            or sorted(set(stops)) != stops or not isinstance(pairs, list) or not pairs):
        raise ValueError("supply increasing public stop offsets and at least one paired trial")
    threshold = plan.get('first_relay_return_by_ns')
    if 'first_relay_return_by_ns' in plan and (type(threshold) is not int or threshold < 0):
        raise ValueError("first relay return threshold must be nonnegative integer nanoseconds")
    entries = plan.get('include_relay_entries', False)
    if type(entries) is not bool:
        raise ValueError("include_relay_entries must be boolean")
    include_relay = plan.get('include_relay_returns', threshold is not None or entries)
    if type(include_relay) is not bool:
        raise ValueError("include_relay_returns must be boolean")
    if entries and not include_relay:
        raise ValueError("relay entries require their matching return samples")
    if threshold is not None and not include_relay:
        raise ValueError("first relay return test requires verified relay observations")
    archives = []
    case_inputs = {}
    profile = None
    for pair in pairs:
        case = pair['case']
        if not isinstance(case, str) or not case:
            raise ValueError("a private retained-case label is required")
        with (base / pair['evaluated_body']).open('rb') as src:
            body = src.read(1025)
        if case_inputs.setdefault(case, body) != body:
            raise ValueError("a retained case has inconsistent private evaluation")
        left_profile, left = projection(base / pair['genuine'], False, body, include_relay_returns=include_relay,
                                        include_relay_entries=entries)
        right_profile, right = projection(base / pair['cover'], True, body, include_relay_returns=include_relay,
                                        include_relay_entries=entries)
        if left_profile != right_profile or profile not in (None, left_profile):
            raise ValueError("audited trials require one public cutoff budget and publication delay")
        profile = left_profile
        first = first_difference(case, left, case, right, stops[-1])
        archives.append((case, left, right, first))
    budget, delay = profile
    results = []
    n = len(archives)
    for stop in stops:
        left, right = [], []
        unequal = 0
        receipt_hits = [0, 0]
        gate_hits = [0, 0]
        hangup_hits = [0, 0]
        relay_hits = [0, 0]
        first_counts = dict(public=0, recipient=0, both=0)
        for case, a, b, first in archives:
            if first is not None and first[0] <= stop:
                first_counts[first[1]] += 1
            x, y = history(case, a, stop), history(case, b, stop)
            for arm, rows in enumerate((x, y)):
                if threshold is not None:
                    relay_hits[arm] += relay_return_by(rows, threshold)
                early = positive_before_receipt(rows)
                hangup_hits[arm] += hangup_or_eof_before_gate(rows, delay)
                receipt_hits[arm] += early
                gate_hits[arm] += early or (delay > 0 and positive_before_receipt(rows, delay))
            unequal += history_key(x) != history_key(y)
            left.append(dict(mass=1, rounds=x))
            right.append(dict(mass=1, rounds=y))
        # Both dictionaries represent complete empirical laws on this projection.
        # With mass one on each side the overlap bound equals exact TV.
        l, r = ({key: Fraction(count, n) for key, count in law(side).items()} for side in (left, right))
        tv = partial_gap_bound(l, r)
        if sum(first_counts.values()) != unequal:
            raise ArithmeticError("first differences disagree with stopped paired histories")
        mismatch = Fraction(unequal, n)
        if tv > mismatch:
            raise ArithmeticError("paired mismatch below empirical total variation")
        result = dict(stop_ns=stop, empirical_joint_tv=str(tv), supplied_pair_mismatch=str(mismatch),
                      first_difference_pairs=first_counts)
        tests = dict(positive_before_receipt=receipt_hits, positive_before_publication_gate=gate_hits,
                     hangup_or_eof_before_publication_gate=hangup_hits)
        if threshold is not None:
            tests['first_relay_return_by_threshold'] = relay_hits
        for name, (genuine, cover) in tests.items():
            gap = Fraction(abs(genuine - cover), n)
            if gap > tv:
                raise ArithmeticError("empirical fixed-test gap exceeds joint total variation")
            result[name] = dict(genuine_hits=genuine, cover_hits=cover, empirical_gap_lower=str(gap))
        results.append(result)
    result = dict(equal_weight_pairs=n, cutoff_budget_ns=budget, publication_delay_ns=delay,
                  stopped_read_projection=results)
    if include_relay:
        result['include_relay_returns'] = True
    if entries:
        result['include_relay_entries'] = True
    if threshold is not None:
        result['first_relay_return_by_ns'] = threshold
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan', type=Path)
    parser.add_argument('--include-relay-returns', action='store_true',
                        help='include verified public forwarding socket return samples')
    parser.add_argument('--include-relay-entries', action='store_true',
                        help='include pre-call samples and returns in recorded order')
    parser.add_argument('--first-relay-return-by-ns', type=int,
                        help='fixed inclusive threshold from epoch start; enables verified relay returns')
    args = parser.parse_args()
    try:
        plan = json.loads(args.plan.read_bytes())
        if args.first_relay_return_by_ns is not None:
            if 'first_relay_return_by_ns' in plan and plan['first_relay_return_by_ns'] != args.first_relay_return_by_ns:
                raise ValueError("CLI threshold differs from plan")
            plan['first_relay_return_by_ns'] = args.first_relay_return_by_ns
        if args.include_relay_entries:
            plan['include_relay_entries'] = True
        if args.include_relay_returns:
            plan['include_relay_returns'] = True
        print(json.dumps(evaluate(plan, args.plan.parent), indent=2))
    except (OSError, AttributeError, IndexError, TypeError, KeyError, ValueError):
        # The CLI may be logged. Do not interpolate paths, labels, keys, or bytes.
        parser.exit(1, 'invalid or incomplete protected audit inputs\n')
