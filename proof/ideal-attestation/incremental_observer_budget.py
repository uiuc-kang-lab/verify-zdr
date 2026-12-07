"""Price all invocations of the one-pass Matches observer in a bounded application run."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys

from setup_population_certificate_data import fields, load_json, natural

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'noise-packets'))
import sequential_packet_calculator as sequential

SCHEMA = 'fv-zdr-one-pass-matches-budget-v1'
CLASSES = ('compile', 'predicate', 'prefix_view', 'scan_visit', 'payload_read', 'arrival', 'vote')


def price(spec):
    fields(spec, ('schema', 'invocation_cap', 'total_token_cap', 'payload_probe_possible',
                  'unit_upper', 'remaining_adversary_environment_upper'), 'one-pass observer budget')
    if spec['schema'] != SCHEMA or type(spec['payload_probe_possible']) is not bool:
        raise ValueError('expected the one-pass Matches budget schema and a boolean payload-probe flag')
    calls = natural(spec['invocation_cap'], 'whole-run invocation cap')
    tokens = natural(spec['total_token_cap'], 'whole-run observed-token cap')
    counts = dict(zip(CLASSES, (calls, calls + tokens, 0, tokens,
                               tokens if spec['payload_probe_possible'] else 0, tokens, calls), strict=True))
    units = spec['unit_upper']
    fields(units, CLASSES, 'common-unit upper prices')
    monitor = sum((count * sequential.risk.ratio(units[name]) for name, count in counts.items()), Fraction())
    other = sequential.risk.ratio(spec['remaining_adversary_environment_upper'])
    return {'caps': counts, 'monitor_upper': str(monitor), 'remaining_upper': str(other),
            'adversary_environment_upper': str(monitor + other)}


def evaluate(spec, resources):
    report = price(spec)
    model = deepcopy(resources)
    if not isinstance(model, dict) or not isinstance(model.get('domain'), dict) or model['domain'].get('kind') != 'runtime':
        raise ValueError('expected a sequential packet runtime template')
    declared = model.get('operation_cost', {})
    if not isinstance(declared, dict):
        raise ValueError('expected packet operation prices')
    interval = declared.get('time')
    fields(interval, ('lower', 'upper'), 'Adversary & Environment time interval')
    cap = Fraction(report['adversary_environment_upper'])
    if sequential.risk.ratio(interval['lower']) > cap:
        raise ValueError('computed cap is below the supplied lower bound')
    if interval['upper'] is None:
        interval['upper'] = str(cap)
    elif cap > sequential.risk.ratio(interval['upper']):
        raise ValueError('observer and remaining work exceed the supplied upper bound')
    return {'observer': report, 'time_interval_used': interval, 'sequential_runtime': sequential.evaluate(model)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('budget', type=Path)
    parser.add_argument('sequential_runtime', type=Path)
    args = parser.parse_args()
    try:
        result = evaluate(load_json(args.budget), load_json(args.sequential_runtime))
        print(json.dumps(result, sort_keys=True, indent=2))
    except (OSError, ValueError) as error:
        parser.exit(1, str(error) + '\n')
