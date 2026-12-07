#!/usr/bin/env python3
"""Check closed public overlap after divergence, degenerate cases and input validation."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from itertools import product
from pathlib import Path

import check_application_bound as archived
import replay_closed_public_application as replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def example():
    def out(l, r, weight):
        return {'left': {'state': ['device', l], 'event': l}, 'right': {'state': ['reference', r], 'event': r},
                'weight': weight}
    # Joint states diverge on every ticket. The two actual columns each still
    # stop with 'denied' on four tickets; their unequal closed histories matter.
    edges = [out('denied', 'denied', 4), out('blocked', 'other stop', 1), out('ready', 'ready', 2)]
    return {'version': 1, 'width': 7, 'steps': 1, 'starts': [{'state': 0, 'history': [], 'weight': 1}],
            'policy': [{'history': [], 'action': 'request'}],
            'kernel': [{'state': 0, 'action': 'request', 'outcomes': edges}],
            'gate': [{'history': [k], 'handoff': k == 'ready'} for k in ('denied', 'blocked', 'other stop', 'ready')]}


def check():
    model = example()
    result = replay.evaluate_kernel(model)
    assert result['joint_first_difference'] == {'public': 1, 'protected_only': 6}
    assert result['matched_closed_joint_tickets'] == 0
    assert result['closed_public_overlap'] == 4 and result['uncovered_weight_per_arm'] == 3
    assert (result['absolute_accept_probability_gap_upper'], result['fair_bit_guess_success_upper']) == ('3/7', '5/7')

    # The two actual columns may hand off after their hidden states diverge.
    # A matched handoff is unnecessary for either theorem on this instance.
    app = replay.application.risk.template(3, 1, 2, 1, 2)
    app.update(prefix=None, arms=None, packet=None)
    case = {'schema': replay.application.SCHEMA, 'application': app, 'measurement': model, 'acquisitions': None}
    both = replay.evaluate_case(case)
    assert both['fair_suffix_tapes'] == 4 and both['packet_and_setup_gap_upper'] == '1'
    assert (both['absolute_accept_probability_gap_upper'], both['fair_bit_guess_success_upper']) == ('3/7', '5/7')
    previous = replay.evaluate_case(archived.case())
    assert previous['closed_public']['absolute_accept_probability_gap_upper'] == '7/8'
    assert previous['packet_and_setup_gap_upper'] == previous['absolute_accept_probability_gap_upper'] == '23/64'
    zero = deepcopy(case)
    zero['measurement']['starts'] = []
    assert replay.evaluate_case(zero)['absolute_accept_probability_gap_upper'] is None

    def row(history, opened, weight):
        return {'history': history, 'handoff': opened, 'weight': weight}

    def tables(l, r):
        return replay.evaluate_tables({'left': l, 'right': r})

    empty = tables([], [])
    assert empty['original_weight_per_arm'] == 0 and empty['fair_bit_guess_success_upper'] is None
    a, b = row([True], False, 2), row([1], False, 2)
    assert tables([a], [b])['closed_public_overlap'] == 0
    split = tables([a], [row([True], False, 1), row([True], False, 1)])
    assert (split['absolute_accept_probability_gap_upper'], split['fair_bit_guess_success_upper']) == ('0', '1/2')
    assert tables([row([], True, 3)], [row([], True, 3)])['absolute_accept_probability_gap_upper'] == '1'
    assert tables([a], [row([True], True, 0), a]) == split
    deep = deepcopy(model)
    deep['steps'] = 2
    # Both columns need a stop rule after divergence despite empty common leaves.
    deep['policy'].extend({'history': g['history'], 'stop': True} for g in deep['gate'])
    stopped = replay.evaluate_kernel(deep)
    assert stopped['closed_public_overlap'] == 28 and stopped['absolute_accept_probability_gap_upper'] == '3/7'

    # Independently enumerate every observer of two closed histories and every
    # possible open acceptance count. Marginals need only agree on total mass.
    laws = [(a, b, 3 - a - b) for a in range(4) for b in range(4 - a)]
    pairs = 0

    def public(law):
        return [row([k], k == 'live', w) for k, w in zip(('x', 'y', 'live'), law)]

    for left, right in product(laws, repeat=2):
        worst = max(abs(live_l - live_r + (left[0] - right[0]) * x + (left[1] - right[1]) * y)
                    for x, y in product((0, 1), repeat=2)
                    for live_l in range(left[2] + 1) for live_r in range(right[2] + 1))
        assert tables(public(left), public(right))['uncovered_weight_per_arm'] == worst
        pairs += 1

    rejected = {}
    for name, left, right, expected in (
            ('conflicting gate', [a], [row([True], True, 2)], 'conflicting handoff'),
            ('mismatched units', [a], [row([True], False, 1)], 'equal total weight'),
            ('boolean weight', [row([], False, True)], [], 'nonnegative integer'),
            ('numeric handoff', [row([], 1, 1)], [a], 'must be a boolean')):
        try:
            tables(left, right)
        except ValueError as error:
            assert expected in str(error)
            rejected[name] = str(error)
        else:
            raise AssertionError(name)

    def pins(paths):
        return {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest() for path in paths}
    return {'parents_sha256': pins([HERE/'closed_public_application_evidence.json', HERE/'application_bound_evidence.json']),
            'inputs_sha256': pins([Path(__file__).resolve(), Path(replay.__file__),
                                   Path(replay.kernel.__file__), Path(replay.application.__file__), Path(archived.__file__),
                                   HERE/'setup_population_certificate_data.py']),
            'illustrative_case': both, 'exhaustive_pairs_of_three_ticket_laws': pairs, 'rejected_inputs': rejected}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example', action='store_true', help='emit the finite input kernel')
    args = parser.parse_args()
    print(json.dumps(example() if args.example else check(), indent=2, sort_keys=True))
