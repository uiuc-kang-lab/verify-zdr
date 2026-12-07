#!/usr/bin/env python3
"""Exercise policy normalization with same-run captures and an entirely stopped stratum."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path

import check_recorded_application_replay as public_case
import recorded_policy_mixture as joined

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def example():
    capture = public_case.replay.load_json(public_case.CAPTURE)
    live = public_case.example(capture)
    stop = deepcopy(live)
    stop['application'].update(arms=None, packet=None)
    stop['acquisitions'] = None
    model = stop['measurement']
    model['width'] = 8
    del model['extract']
    def event(label):
        return {'state': 'end', 'event': label}
    model['kernel'][0]['outcomes'] = [
        {'left': event('stopped'), 'right': event('stopped'), 'weight': 7},
        {'left': event('stopped'), 'right': event('other stop'), 'weight': 1}]
    model['gate'] = [{'history': [s], 'handoff': False} for s in ('stopped', 'other stop')]
    return {'schema': joined.policy_mixture.SCHEMA, 'seeds': [
        {'seed': 'captured setup', 'weight': 1, 'case': {'application': live, 'captures': {'left': capture, 'right': capture}}},
        {'seed': 'closed prefix', 'weight': 3, 'case': {'application': stop, 'captures': None}},
        {'seed': 'unused', 'weight': 0}]}


def check(doc):
    report = joined.evaluate(doc)
    if (report['weight_per_arm'], report['absolute_gap_tickets_upper'], report['absolute_accept_probability_gap_upper']) != (224, 45, '45/224'):
        raise ValueError('wrong probability normalization in captured example')
    controls = {}
    for name, change in (
        ('omit_capture', lambda x: x['seeds'][0]['case'].update(captures=None)),
        ('swap_captured_status', lambda x: x['seeds'][0]['case']['captures']['left']['rows'][0].update(end='Terminal')),
    ):
        case = deepcopy(doc)
        change(case)
        try:
            joined.evaluate(case)
        except ValueError as exc:
            text = str(exc)
            expected = 'requires captures' if name == 'omit_capture' else 'differ from the supplied capture'
            if expected not in text:
                raise
            controls[name] = text
        else:
            raise ValueError('accepted changed capture '+name)

    def pins(paths):
        return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    return {'parents_sha256': pins([HERE/'policy_mixture_evidence.json', HERE/'recorded_application_replay_evidence.json']),
            'inputs_sha256': pins([Path(__file__).resolve(), Path(joined.__file__), Path(joined.policy_mixture.__file__),
                                   Path(public_case.__file__), public_case.CAPTURE, Path(public_case.replay.__file__)]),
            'captured_example': report, 'input_controls': controls}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--example', action='store_true')
    case = example()
    print(json.dumps(case if cli.parse_args().example else check(case), indent=2, sort_keys=True))
