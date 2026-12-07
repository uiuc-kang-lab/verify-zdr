#!/usr/bin/env python3
"""Run a stopping monitor on the native public relay archives and check its finite lower-count certificate."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

import native_relay_stopping as relay
import replay_censored_application as censored
from setup_population_certificate_data import canonical, digest, load_json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def example():
    # A public three-way experiment over observation of fixed-input QEMU archives.
    # The final scenario deliberately has no certified terminal outcome.
    cells, populations = {}, {}
    for arm, cpu in [('left', 'max'), ('right', 'cortex-a53')]:
        stream = relay.archived('honest', cpu)
        rows = []
        for n in (0, 2, 10_000):
            stopped = relay.cut(stream, relay.after_writes('first', 'framed/service', n))
            observed = {'requested_write_count': n, 'record': stopped}
            if stopped['reason'] == 'public stop':
                outcome = {'kind': 'stopped', 'completed_prefix': [], 'completed_suffix': [], 'observed': observed}
                k = canonical(outcome)
                cell = cells.setdefault(k, {'observation': outcome, 'left': 0, 'right': 0})
                cell[arm] += 1
            else:
                outcome = {'kind': 'prefix_only', 'observed': observed}
            rows.append({'outcome': outcome, 'weight': 1})
        populations[arm] = rows
    return {'schema': censored.SCHEMA, 'total': 3, 'credit_stops': True,
            'cells': list(cells.values()), 'populations': populations}


def check():
    case = example()
    answer = censored.evaluate(case)
    assert answer['common_certified_weight'] == {'closed': 0, 'stopped': 2}
    assert answer['absolute_accept_probability_gap_upper'] == '1/3' and answer['fair_bit_guess_success_upper'] == '2/3'
    lower_only = dict(case, populations=None)
    assert censored.evaluate(lower_only) == answer | {'case_sha256': digest(lower_only), 'unwitnessed_tickets': None,
                                                      'lower_count_evidence': 'external'}
    subset = deepcopy(case)
    subset['populations']['coverage'] = 'subset'
    subset['populations']['right'].pop()  # No seen occurrence is manufactured for the missing ticket.
    partial = censored.evaluate(subset)
    assert partial['unwitnessed_tickets'] == {'left': 0, 'right': 1}
    assert partial['common_certified_weight'] == answer['common_certified_weight'] and partial['uncovered_tickets'] == 1

    assert censored.evaluate(dict(case, credit_stops=False, cells=[]))['uncovered_tickets'] == 3
    assert censored.evaluate(dict(lower_only, total=0, cells=[]))['fair_bit_guess_success_upper'] is None

    # Ordinary closed cells and genuine terminal-stop cells are disjoint.
    a = {'kind': 'closed', 'history': [True]}
    complete = {'kind': 'complete', 'history': [True], 'handoff': False, 'suffix': []}
    extra = deepcopy(case)
    extra['total'] += 2
    for rows in extra['populations'].values():
        rows.extend({'outcome': deepcopy(complete), 'weight': 1} for _ in range(2))
    extra['cells'].append({'observation': a, 'left': 1, 'right': 2})
    both = censored.evaluate(extra)
    assert both['common_certified_weight'] == {'closed': 1, 'stopped': 2} and both['uncovered_tickets'] == 2

    controls = {}

    def reject(name, changed, diagnostic):
        try:
            censored.evaluate(changed)
        except ValueError as error:
            if diagnostic not in str(error):
                raise
            controls[name] = str(error)
        else:
            raise AssertionError(name)

    changed = deepcopy(case)
    changed['cells'][0]['right'] = 2
    reject('overstated right lower count', changed, 'insufficient weight')
    changed = deepcopy(case)
    changed['populations']['right'][1]['outcome']['observed']['record']['events'][-1]['bytes'] = '000000'
    reject('different partial bytes on one arm', changed, 'insufficient weight')
    changed = deepcopy(case)
    changed['cells'].append(changed['cells'][0])
    reject('duplicate certificate cell', changed, 'duplicate observation')
    changed = deepcopy(case)
    changed['cells'][0]['observation'] = changed['populations']['left'][-1]['outcome']
    reject('archive exhaustion used as a certified stop', changed, 'requires a complete')
    reject('terminal stop spent in conservative mode', dict(case, credit_stops=False), 'requires a complete')
    reject('different common total', dict(case, total=5), 'differ from the declared')
    changed = deepcopy(extra)
    for r in changed['populations']['right'][-2:]:
        r['outcome']['history'] = [1]
    reject('JSON boolean collapsed to integer', changed, 'insufficient weight')
    changed = deepcopy(extra)
    for r in changed['populations']['right'][-2:]:
        r['outcome']['handoff'] = True
    reject('one-sided gate', changed, 'common gate')
    changed = deepcopy(extra)
    for r in changed['populations']['right'][-2:]:
        r['outcome']['suffix'] = ['visible response']
    reject('nonempty suffix used as a closed ballot', changed, 'insufficient weight')
    changed = deepcopy(lower_only)
    changed['cells'][0]['left'] = 4
    reject('lower weights exceed the entire law', changed, 'exceed the common total')

    left = relay.archived('honest', 'max')
    right = relay.archived('honest', 'cortex-a53')
    assert canonical(left) == canonical(right)
    first = case['populations']['left'][1]['outcome']['observed']['record']['events']
    assert [e['kind'] for e in first] == ['read', 'read', 'write', 'write']
    assert first[2]['bytes'] + first[3]['bytes'] == first[1]['bytes'][:12]

    def until_cut():
        yield from first
        raise AssertionError('monitor read past its stop')
    assert relay.cut(until_cut(), relay.after_writes('first', 'framed/service', 2))['events'] == first

    raw = load_json(relay.native.SHORT)['schedules']['max']['honest']
    public_only = deepcopy(raw)
    for peer in public_only['peers'].values():
        # The monitor uses only the independent public frame commitments.
        for field in ('private_response_hex', 'client_private_status', 'service_verdict'):
            peer.pop(field)
    assert relay.tokens(public_only, 'honest') == left
    for name, delta in [('unfinished delivered frame', -1), ('extra delivered byte', 1)]:
        changed = deepcopy(raw)
        changed['relay'][2]['write_sizes'][0] += delta
        try:
            relay.tokens(changed, 'honest')
        except ValueError as error:
            assert ('end of its source frame' in str(error) if delta > 0 else 'leaves bytes' in str(error))
            controls[name] = str(error)
        else:
            raise AssertionError(name)

    def pins(paths):
        return {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}
    return {'parents_sha256': pins([HERE/'censored_application_evidence.json', HERE/'stopped_public_observer_evidence.json']),
            'inputs_sha256': pins([Path(__file__).resolve(), Path(relay.__file__), Path(censored.__file__),
                                   Path(censored.risk.__file__), HERE/'setup_population_certificate_data.py', relay.RELAY, relay.native.SHORT, relay.native.MODEL]),
            'scope': 'public stopping monitor on fixed honest relay archives; the native runs continued',
            'monitor_bound': answer, 'mixed_certificate_example': both, 'unequal_coverage_example': partial,
            'honest_relay_tokens': len(left), 'honest_token_sha256': digest(left),
            'after_two_writes': {'tokens': len(first), 'delivered_bytes': sum(len(t['bytes'])//2 for t in first if t['kind'] == 'write')},
            'equal_complete_relay_observations_across_cpu_fixtures': True,
            'input_controls': controls}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example', action='store_true', help='emit the exact three-scenario numerical case')
    args = parser.parse_args()
    print(json.dumps(example() if args.example else check(), indent=2, sort_keys=True))
