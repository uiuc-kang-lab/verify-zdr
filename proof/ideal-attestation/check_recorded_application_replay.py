#!/usr/bin/env python3
"""Join the serialized public acquisition fixture to the numerical application replay."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path

import replay_recorded_application as replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CAPTURE = HERE/'recorded_setup_export_samples.json'


def example(capture):
    # The exporter exercises the existing u16 stop-summary format. Build a
    # hypothetical measured device with one public event per emitted item.
    rows = capture['rows']
    grouped = Counter()
    first = {}
    for row in rows:
        if len(row['history']) != 1 or not row['attempts']:
            raise ValueError('wrong fixture public label or empty acquisition')
        h = row['history'][0]
        grouped[h] += row['weight']
        first.setdefault(h, row)

    fake_state = {'snapshot': 'fixture snapshot', 'challenger': 'fixture challenger', 'words': [0]}
    initial = 'start'
    outcomes, gates, extraction, measured = [], [], [], []
    for event, weight in sorted(grouped.items()):
        representative = first[event]
        endpoint = {'state': 'end', 'event': event}
        outcomes.append({'left': endpoint, 'right': deepcopy(endpoint), 'weight': weight})
        gates.append({'history': [event], 'handoff': representative['handoff']})
        extraction.append({'state': 'end', 'history': [event], 'residual': fake_state})
        measured.append({'weight': weight, 'history': [event], 'attempts': [representative['attempts'][0]],
                         'end': representative['end'], 'handoff': representative['handoff'], 'residual': fake_state})
    model = {'version': 1, 'width': sum(grouped.values()), 'steps': 1,
             'starts': [{'state': initial, 'history': [], 'weight': 1}],
             'policy': [{'history': [], 'action': 'summarize'}],
             'kernel': [{'state': initial, 'action': 'summarize', 'outcomes': outcomes}],
             'gate': gates, 'extract': {s: deepcopy(extraction) for s in ('left', 'right')}}
    app = replay.application.risk.template(3, 1, 2, 1, 0)
    app['prefix'] = None
    app['arms'] = {s: {'setup': None, 'rounds': [{'public': 0, 'private': 0}]} for s in ('left', 'right')}
    for key, value in app['packet']['primitive_upper'].items():
        if value is None:
            app['packet']['primitive_upper'][key] = '1/' + str(2**200)
    acquired = [{**r, 'residual': deepcopy(fake_state)} for r in rows]
    pop = dict(version=1, limit=2, strict=False, suffix_bits=0, left=acquired, right=measured)
    return {'schema': replay.application.SCHEMA, 'application': app, 'measurement': model,
            'acquisitions': {s: {'population': deepcopy(pop), 'certificate': None} for s in ('left', 'right')}}


def check(capture, case):
    out = replay.evaluate(case, capture, capture)
    assert out['bound']['weight_per_arm'] == 7
    for arm in ('left', 'right'):
        public = out['acquired_public_records'][arm]
        cert = out['acquisitions'][arm]
        assert public['attempt_length_mismatch_weight'] == 6
        assert cert['refined_public'] == 6 * cert['scale'] and cert['refined_residual'] == 0
    assert out['bound']['absolute_accept_probability_gap_upper'] == '3/7'

    split = deepcopy(capture)
    split['rows'] = [{**row, 'weight': 1} for row in reversed(capture['rows']) for _ in range(row['weight'])]
    assert replay.evaluate(case, split, capture)['bound'] == out['bound']
    controls = {}
    for key in ('attempts', 'end', 'history', 'handoff', 'weight'):
        changed = deepcopy(capture)
        row = next(r for r in changed['rows'] if r['weight'] and r['handoff'])
        if key == 'attempts':
            row[key][0]['packets'][-1]['reply'] = None
        elif key == 'end':
            row[key] = 'Terminal'
        elif key == 'history':
            row[key] = ['0000']
        elif key == 'weight':
            row[key] += 1
        else:
            row[key] = False
        try:
            replay.evaluate(case, capture, changed)
        except ValueError as e:
            if 'differ from the supplied capture' not in str(e):
                raise
            controls[key] = str(e)
        else:
            raise ValueError('accepted changed public '+key)
    # Both captures could individually match their populations and still request
    # different first challenges at the same empty history.
    different = deepcopy(capture)
    for row in different['rows']:
        row['attempts'][0]['request']['challenge'] = '71' * 32
    try:
        replay.observed_policy((capture, different))
    except ValueError as e:
        if 'different requests at the same history' not in str(e):
            raise
        controls['split_policy'] = str(e)
    else:
        raise ValueError('accepted different policies on the two arms')

    def pins(paths):
        return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    return {'parents_sha256': pins([HERE/'recorded_setup_export_evidence.json', HERE/'represented_application_tables_evidence.json']),
            'inputs_sha256': pins([CAPTURE, Path(__file__).resolve(), Path(replay.__file__), Path(replay.application.__file__)]),
            'public_fixture_original_weight': 7, 'public_framing_mismatch_weight': 6,
            'distinct_reached_choices': out['reached_policy_decisions'],
            'conditional_one_event_example_gap': out['bound']['absolute_accept_probability_gap_upper'],
            'example_case_sha256': out['case_sha256'], 'input_controls': controls}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--example', action='store_true')
    opts = cli.parse_args()
    captured = replay.load_json(CAPTURE)
    case = example(captured)
    print(json.dumps(case if opts.example else check(captured, case), sort_keys=True, indent=2))
