#!/usr/bin/env python3
"""Replay the same finite acquisition fixture with one emitted event per attempt."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

import attempt_event_format_codec as codec
import check_recorded_application_replay as summary
import replay_recorded_application as replay
from setup_population_certificate_data import canonical, load_json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVENTS = HERE / 'attempt_event_format_samples.json'
LIMIT = 2  # Public configuration of the compiled fixture.
ARMS = ('left', 'right')


def same_acquisitions(old, new):
    # Preserve individual occurrences (including zero weight) in fixture order.
    keys = ('attempts', 'end', 'handoff', 'weight')

    def occurrences(capture):
        return canonical([[row[k] for k in keys] for row in capture['rows']])

    if occurrences(old) != occurrences(new):
        raise ValueError('different acquired requests, outcomes, gates or weights')
    if old['label_codec'] != 'u16-be' or new['label_codec'] != 'attempt-event-v1':
        raise ValueError('expected the stop-summary and per-attempt capture codecs')


def decide(table, history, decision):
    key = canonical(history)
    if canonical(table.setdefault(key, decision)) != canonical(decision):
        raise ValueError('ambiguous public decision at the same observed prefix')


def example(old, new, *, charge_open):
    """Construct a comparator with an enumerated initial ticket and a deterministic transition."""
    same_acquisitions(old, new)
    starts, kernel, policy, gates, extract = [], [], {}, {}, []
    acquired, measured = [], []
    for ticket, row in enumerate(new['rows']):
        history, attempts, weight = row['history'], row['attempts'], row['weight']
        if len(history) != len(attempts) or len(history) > LIMIT:
            raise ValueError('per-attempt framing differs from the acquired length')
        if canonical([codec.decode_event(v) for v in history]) != canonical(attempts):
            raise ValueError('event bytes decode to different public attempts')
        if codec.reason(history, LIMIT) != row['end']:
            raise ValueError('event stream decodes to a different setup end')
        # Each table entry belongs to the concrete finite example. The real
        # private session is never read from the public export.
        retained = {'snapshot': ['acquired', ticket], 'challenger': ticket, 'words': [0]}
        endpoint = deepcopy(retained)
        if charge_open and row['handoff']:
            endpoint['snapshot'] = ['comparator', ticket]
        acquired.append(dict(row, residual=retained))
        measured.append(dict(row, residual=endpoint))
        if not weight:
            continue
        starts.append({'state': [ticket, 0], 'history': [], 'weight': weight})
        for depth, (event, attempt) in enumerate(zip(history, attempts)):
            action = attempt['request']
            decide(policy, history[:depth], {'history': history[:depth], 'action': action})
            child = {'state': [ticket, depth + 1], 'event': event}
            kernel.append({'state': [ticket, depth], 'action': action,
                           'outcomes': [{'left': child, 'right': child, 'weight': 1}]})
        if len(history) < LIMIT:
            decide(policy, history, {'history': history, 'stop': True})
        decide(gates, history, {'history': history, 'handoff': row['handoff']})
        if row['handoff']:
            extract.append({'state': [ticket, len(history)], 'history': history, 'residual': endpoint})

    model = {'version': 1, 'width': 1, 'steps': LIMIT, 'starts': starts, 'kernel': kernel,
             'policy': list(policy.values()), 'gate': list(gates.values()),
             'extract': {arm: extract for arm in ARMS}}
    # Hold the suffix, query envelope, and illustrative primitive inputs fixed
    # across the previously archived summary and this per-attempt comparison.
    app = summary.example(old)['application']
    population = {'version': 1, 'limit': LIMIT, 'strict': False, 'suffix_bits': 0,
                  'left': acquired, 'right': measured}
    return {'schema': replay.application.SCHEMA, 'application': app, 'measurement': model,
            'acquisitions': {arm: {'population': population, 'certificate': None} for arm in ARMS}}


def check(old, new):
    baseline = replay.evaluate(summary.example(old), old, old)
    counts = {}
    for charge_open in (False, True):
        case = example(old, new, charge_open=charge_open)
        result = replay.evaluate(case, new, new)
        prefix = result['bound']['prefix']
        assert prefix == {'total': 7, 'matched_open': 3, 'matched_closed': 4, 'bad': 0}
        for arm in ARMS:
            previous = baseline['acquisitions'][arm]
            assert previous['refined_public'] == 6 * previous['scale']
            current = result['acquisitions'][arm]
            assert current['refined_public'] == 0
            assert current['refined_residual'] == (3 if charge_open else 0) * current['scale']
            assert result['acquired_public_records'][arm]['attempt_length_mismatch_weight'] == 0
        key = 'all_open_residuals_disjoint' if charge_open else 'equal_residuals'
        counts[key] = {'case_sha256': result['case_sha256'], 'setup_public_weight_per_arm': 0,
                       'setup_residual_weight_per_arm': 3 if charge_open else 0,
                       'conditional_acceptance_gap_upper': result['bound']['absolute_accept_probability_gap_upper']}

    changed = deepcopy(new)
    denied = next(row for row in changed['rows'] if row['attempts'][-1]['result'] == 11)
    denied['attempts'][-1]['request']['response'] += 1
    try:
        example(old, changed, charge_open=True)
    except ValueError as err:
        assert 'different acquired requests' in str(err)
    else:
        raise AssertionError('changed request accepted with identical history length')

    collapsed = deepcopy(new)
    denied = next(row for row in collapsed['rows'] if row['attempts'][-1]['result'] == 11)
    silent = next(row for row in collapsed['rows'] if row['attempts'][-1]['result'] == 15)
    silent['history'] = denied['history']
    try:
        replay.evaluate(example(old, collapsed, charge_open=True), collapsed, collapsed)
    except ValueError as err:
        assert 'different public attempts' in str(err)
    else:
        raise AssertionError('collapsed distinct terminal observations')

    def pins(paths):
        return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}
    return {'parents_sha256': pins([HERE/'attempt_event_format_evidence.json', HERE/'recorded_application_replay_evidence.json']),
            'inputs_sha256': pins([EVENTS, summary.CAPTURE, Path(__file__).resolve(), Path(replay.__file__),
                                   Path(summary.__file__), Path(replay.application.__file__), Path(codec.__file__)]),
            'scope': 'deterministic toy acquisition, private initial ticket comparator and illustrative suffix inputs',
            'original_weight': 7, 'closed_weight': 4, 'open_weight': 3,
            'summary_public_mismatch_weight_per_arm': 6, 'per_attempt_public_mismatch_weight_per_arm': 0,
            'private_state_scenarios': counts}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example', choices=['equal', 'disjoint'], help='emit a complete numerical input')
    args = parser.parse_args()
    old, new = load_json(summary.CAPTURE), load_json(EVENTS)
    output = example(old, new, charge_open=args.example == 'disjoint') if args.example else check(old, new)
    print(json.dumps(output, indent=2, sort_keys=True))
