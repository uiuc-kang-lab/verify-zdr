"""Price the compiled typed stop observer within the selected packet runtime envelope."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
from math import isqrt
import struct
from pathlib import Path
import sys

from setup_population_certificate_data import load_json, natural

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'noise-packets'))
import packet_runtime_envelope as envelope

CLASSES = ('compile', 'predicate', 'prefix_view', 'scan_visit', 'payload_read', 'arrival', 'vote')
U64_MAX = 2**64 - 1
USIZE_MAX = 2**(8 * struct.calcsize('P')) - 1
LIMIT = min(USIZE_MAX, U64_MAX - 1, (isqrt(1 + 8 * U64_MAX) - 1) // 2)


def caps(tokens, first):
    n = natural(tokens, 'uniform public token cap')
    if n > LIMIT or type(first) is not bool:
        raise ValueError('token cap must fit the verified usize and triangular u64 counters, and the probe flag must be boolean')
    visits = n * (n + 1) // 2
    return dict(zip(CLASSES, (1, n + 1, n + 1, visits, visits if first else 0, n, 1), strict=True))


def price(spec):
    fields = {'token_cap', 'payload_probe', 'unit_upper', 'remaining_adversary_environment_upper'}
    if not isinstance(spec, dict) or set(spec) != fields:
        raise ValueError('expected stop observer cost specification')
    units = spec['unit_upper']
    if not isinstance(units, dict) or set(units) != set(CLASSES):
        raise ValueError('supply a nonnegative exact price for every operation class')
    counts = caps(spec['token_cap'], spec['payload_probe'])
    charge = sum((amount * envelope.risk.ratio(units[name]) for name, amount in counts.items()), Fraction())
    rest = envelope.risk.ratio(spec['remaining_adversary_environment_upper'])
    return {'caps': counts, 'monitor_upper': str(charge), 'remaining_upper': str(rest),
            'adversary_environment_upper': str(rest + charge)}


def packet(spec, resource):
    report = price(spec)
    model = deepcopy(resource)
    prior = model.get('operation_cost', {}).get('time')
    if type(prior) is not dict or set(prior) != {'lower', 'upper'}:
        raise ValueError('expected an Adversary & Environment time field')
    derived = Fraction(report['adversary_environment_upper'])
    lower = envelope.risk.ratio(prior['lower'])
    upper = prior['upper']
    if lower > derived:
        raise ValueError('composed time cap is below the declared lower bound')
    if upper is None:
        model['operation_cost']['time'] = dict(lower=prior['lower'], upper=str(derived))
    elif derived > envelope.risk.ratio(upper):
        raise ValueError('composed observer and remaining work exceed the declared time upper bound')
    return {'observer': report, 'time_interval_used': model['operation_cost']['time'], 'packet_runtime': envelope.evaluate(model)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('costs', type=Path)
    parser.add_argument('--packet', type=Path, help='supply the selected packet resource domain and operation prices')
    args = parser.parse_args()
    try:
        spec = load_json(args.costs)
        out = packet(spec, load_json(args.packet)) if args.packet else price(spec)
        print(json.dumps(out, indent=2, sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.exit(1, str(exc) + '\n')
