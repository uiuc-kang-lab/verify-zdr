#!/usr/bin/env python3
"""Replay a finite application case, its arithmetic and its input diagnostics."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path

import replay_application_bound as joined

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def residual(name):
    return {'snapshot': name, 'challenger': 'finite example', 'words': [17, 23]}


def case():
    # Width 16, one prefix step. The last two edges have different protected
    # endpoints; on one of them even the public event is identical.
    def outcome(ls, le, rs, re, w):
        return {'left': {'state': ls, 'event': le}, 'right': {'state': rs, 'event': re}, 'weight': w}

    transitions = [outcome('A', 'ok', 'A', 'ok', 12), outcome('B', 'deny', 'B', 'deny', 2),
                   outcome('A', 'ok', 'C', 'ok', 1), outcome('B', 'deny', 'C', 'ok', 1)]
    extracts = [{'state': name, 'history': [label], 'residual': residual(name)}
                for name, label in (('A', 'ok'), ('B', 'deny'), ('C', 'ok'))]
    model = {'version': 1, 'width': 16, 'steps': 1, 'starts': [{'state': 'init', 'history': [], 'weight': 1}],
             'policy': [{'history': [], 'action': 'run'}],
             'kernel': [{'state': 'init', 'action': 'run', 'outcomes': transitions}],
             'gate': [{'history': ['ok'], 'handoff': True}, {'history': ['deny'], 'handoff': False}],
             'extract': {'left': extracts[:2], 'right': extracts}}
    def row(name, label, w):
        return dict(weight=w, history=[label], attempts=[label], end='Limit' if label == 'ok' else 'Terminal',
                    handoff=label == 'ok', residual=residual(name))

    dev = [row('A', 'ok', 13), row('B', 'deny', 3)]
    ref = [row('A', 'ok', 12), row('B', 'deny', 2), row('C', 'ok', 2)]
    acquired = [row('A', 'ok', 12), row('X', 'ok', 1), row('B', 'deny', 3)]
    def population(rows, measures):
        p = dict(version=1, limit=1, strict=False, suffix_bits=2, left=rows, right=measures)
        return {'population': p, 'certificate': None}

    application = joined.risk.template(3, 2, 1, 2, 1)
    application['prefix'] = None
    application['arms'] = {'left': {'setup': None, 'rounds': [{'public': 1, 'private': 0}, {'public': 0, 'private': 0}]},
                           'right': {'setup': None, 'rounds': [{'public': 0, 'private': 0}, {'public': 0, 'private': 1}]}}
    # The five unspecified families are supplied artificial bounds solely for this example.
    estimates = application['packet']['primitive_upper']
    for name, value in estimates.items():
        if value is None:
            estimates[name] = '1/' + str(2**200)
    return {'schema': joined.SCHEMA, 'measurement': model, 'application': application,
            'acquisitions': {'left': population(acquired, dev), 'right': population(deepcopy(ref), ref)}}


def receipt():
    document = case()
    checked = joined.evaluate(document)
    result = checked['bound']
    expected = dict(weight_per_arm=64, absolute_gap_tickets_upper=23, absolute_accept_probability_gap_upper='23/64',
                    fair_bit_guess_success_upper='87/128')
    for key, value in expected.items():
        if result[key] != value:
            raise ValueError(f'unexpected example {key}: {result[key]!r}')
    if result['prefix'] != dict(total=16, matched_open=12, matched_closed=2, bad=2):
        raise ValueError('unexpected matched or diverged prefix mass')
    if checked['public_history_overlap'] != {'open': 13, 'closed': 2}:
        raise ValueError('unexpected public overlap on the measured histories')
    # Replay supplied witnesses through precisely the same interface as generated ones.
    supplied = deepcopy(document)
    for pair in supplied['acquisitions'].values():
        pair['certificate'] = joined.certificate.construct(pair['population'])
    if joined.evaluate(supplied)['bound'] != result:
        raise ValueError('generated and supplied certificates produced different bounds')

    def cross_format(d):
        # A surplus acquired row can have a different label while each individual
        # side still defines a function on its own observed histories.
        left = d['acquisitions']['left']['population']['left']
        for row in left:
            if row['history'] == ['ok']:
                row['history'] = ['other']
    def crossed_gate(d):
        row = d['acquisitions']['left']['population']['left'][0]
        row.update(history=['unexpected'], attempts=['left sample'], handoff=True)
        opposite = d['acquisitions']['right']['population']['left'][0]
        opposite.update(history=['unexpected'], attempts=['right sample'], handoff=False)
    def forged_witness(d):
        proof = d['acquisitions']['left']
        proof['certificate'] = joined.certificate.construct(proof['population'])
        proof['certificate']['report']['budget'] = 0

    def contradictory_policy(d):
        row = deepcopy(d['acquisitions']['left']['population']['left'][0])
        row.update(weight=0, attempts=[], end='Policy', history=[], handoff=False)
        d['acquisitions']['left']['population']['left'].append(row)

    changes = [
        ('replace_computed_prefix', lambda d: d['application'].update(prefix=dict(total=16, bad=0, matched_open=14))),
        ('give_setup_words_to_other_row', lambda d: d['acquisitions']['left']['population']['left'][0]['residual'].update(words=[])),
        ('different_acquired_format', cross_format),
        ('different_common_gate', crossed_gate),
        ('stop_and_request', contradictory_policy),
        ('substitute_measured_residual', lambda d: d['acquisitions']['right']['population']['right'][2]['residual'].update(challenger='elsewhere')),
        ('reverse_the_measured_columns', lambda d: d.update(acquisitions={k: d['acquisitions'][v] for k, v in [('left','right'),('right','left')]})),
        ('reuse_a_shorter_horizon', lambda d: d['acquisitions']['left']['population'].update(suffix_bits=1)),
        ('erase_certificate_charge', forged_witness),
        ('omit_positive_witnesses', lambda d: d.update(acquisitions=None)),
    ]
    expected_errors = {
        'replace_computed_prefix': 'supplies the prefix counts',
        'give_setup_words_to_other_row': 'too few retained words',
        'different_acquired_format': 'different public labels',
        'different_common_gate': 'different handoff decisions',
        'stop_and_request': 'both stops and continues',
        'substitute_measured_residual': 'measured right endpoint measure',
        'reverse_the_measured_columns': 'measured left endpoint measure',
        'reuse_a_shorter_horizon': 'different setup horizon',
        'erase_certificate_charge': 'differ from independent replay',
        'omit_positive_witnesses': 'requires both acquisition populations',
    }
    messages = {}
    for name, mutate in changes:
        bad = deepcopy(document)
        mutate(bad)
        try:
            joined.evaluate(bad)
        except ValueError as exc:
            if expected_errors[name] not in str(exc):
                raise ValueError(f'wrong diagnostic for {name}') from exc
            messages[name] = str(exc)
        else:
            raise ValueError('accepted a changed example: ' + name)

    closed = deepcopy(document)
    for gate in closed['measurement']['gate']:
        gate['handoff'] = False
    del closed['measurement']['extract']
    closed['application'].update(arms=None, packet=None)
    closed['acquisitions'] = None
    closed_bound = joined.evaluate(closed)['bound']
    if (closed_bound['absolute_gap_tickets_upper'], closed_bound['absolute_accept_probability_gap_upper']) != (8, '1/8'):
        raise ValueError('wrong closed-prefix branch')
    empty = deepcopy(closed)
    empty['measurement']['starts'] = []
    no_tickets = joined.evaluate(empty)['bound']
    if no_tickets['weight_per_arm'] or no_tickets['fair_bit_guess_success_upper'] is not None:
        raise ValueError('empty population has no normalized probability')
    return checked, closed_bound, messages


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example', action='store_true', help='write the complete finite input JSON')
    opts = parser.parse_args()
    if opts.example:
        output = case()
    else:
        checked, closed, controls = receipt()
        parents = list(joined.risk.PINS) + [HERE/'measured_history_overlap_evidence.json',
                                            HERE.parent/'noise-packets/application_risk_evidence.json']
        inputs = sorted([*HERE.glob('setup_population_certificate*.py'), *HERE.glob('measured_prefix_kernel*.py'),
                         *HERE.parent.glob('noise-packets/application_risk_*.py'),
                         Path(__file__).resolve(), Path(joined.__file__)])
        def pins(paths):
            return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
        output = {'parents_sha256': pins(parents), 'inputs_sha256': pins(inputs),
                  'game_sha256': checked['bound']['game_sha256'], 'example_case_sha256': checked['case_sha256'],
                  'example_prefix': checked['bound']['prefix'], 'example_overlap': checked['public_history_overlap'],
                  'example_fraction': checked['bound']['absolute_accept_probability_gap_upper'],
                  'closed_example_fraction': closed['absolute_accept_probability_gap_upper'], 'input_controls': controls}
    print(json.dumps(output, indent=2, sort_keys=True))
