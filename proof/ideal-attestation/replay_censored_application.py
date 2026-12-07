#!/usr/bin/env python3
"""Bound application acceptance from lower counts on disjoint, terminal public observations."""
import argparse
from collections import Counter
import json

from replay_application_bound import risk
from setup_population_certificate_data import array, canonical, digest, exact_json, fields, load_json, natural

SCHEMA = 'fv-zdr-censored-application-v1'
ARMS = ('left', 'right')


def stopped(value):
    fields(value, ('kind', 'completed_prefix', 'completed_suffix', 'observed'), 'terminal stopped record')
    array(value['completed_prefix'], 'completed prefix')
    array(value['completed_suffix'], 'completed suffix')
    return canonical(value)


def key(value, *, credit_stops):
    if isinstance(value, dict) and value.get('kind') == 'closed':
        fields(value, ('kind', 'history'), 'closed cell')
        array(value['history'], 'complete closed history')
        return canonical(value)
    if isinstance(value, dict) and value.get('kind') == 'stopped' and credit_stops:
        return stopped(value)
    raise ValueError('a lower-count cell requires a complete closed history or an enabled terminal stop')


def eligible(outcome, gates, positive, credit_stops):
    if not isinstance(outcome, dict):
        raise ValueError('population outcome must carry its observation tag')
    kind = outcome.get('kind')
    if kind == 'stopped':
        tag = stopped(outcome)
        return tag if credit_stops else None
    if kind == 'prefix_only':
        fields(outcome, ('kind', 'observed'), 'unfinished observation')
        return None
    if kind != 'complete':
        raise ValueError('unknown population observation tag')
    fields(outcome, ('kind', 'history', 'handoff', 'suffix'), 'complete observation')
    h = array(outcome['history'], 'complete history')
    suffix = array(outcome['suffix'], 'observed suffix')
    opened = outcome['handoff']
    if type(opened) is not bool:
        raise ValueError('handoff must be a boolean')
    if positive and gates.setdefault(canonical(h), opened) != opened:
        raise ValueError('common gate gives different answers on one complete public history')
    if not opened and not suffix:
        return canonical({'kind': 'closed', 'history': h})
    return None


def evaluate(case):
    fields(case, ('schema', 'total', 'credit_stops', 'cells', 'populations'), 'censored application input')
    exact_json(case)
    if case['schema'] != SCHEMA or type(case['credit_stops']) is not bool:
        raise ValueError('unknown schema or invalid terminal-stop credit mode')
    w = natural(case['total'], 'whole application tickets per arm')
    lower = {a: {} for a in ARMS}
    common = {'closed': 0, 'stopped': 0}
    for cell in array(case['cells'], 'lower-count cells'):
        fields(cell, ('observation', *ARMS), 'lower-count cell')
        obs = cell['observation']
        k = key(obs, credit_stops=case['credit_stops'])
        if k in lower['left']:
            raise ValueError('duplicate observation in lower-count certificate')
        for arm in ARMS:
            lower[arm][k] = natural(cell[arm], arm+' lower count')
        common[obs['kind']] += min(lower['left'][k], lower['right'][k])
    if any(sum(counts.values()) > w for counts in lower.values()):
        raise ValueError('disjoint lower counts exceed the common total')

    pairs = case['populations']
    missing = None
    if pairs is not None:
        fields(pairs, (*ARMS, 'coverage') if type(pairs) is dict and 'coverage' in pairs else ARMS,
               'optional population witnesses')
        coverage = pairs.get('coverage', 'full')
        if coverage not in ('full', 'subset'):
            raise ValueError('witness coverage must be full or subset')
        missing, gates = {}, {}
        for arm in ARMS:
            counts, total = Counter(), 0
            for row in array(pairs[arm], arm+' weighted witnesses'):
                fields(row, ('outcome', 'weight'), 'weighted witness')
                n = natural(row['weight'], 'witness weight')
                k = eligible(row['outcome'], gates, n > 0, case['credit_stops'])
                if k is not None:
                    counts[k] += n
                total += n
            if total > w or (coverage == 'full' and total != w):
                raise ValueError('witness weights differ from the declared whole-ticket total or exceed it')
            missing[arm] = w - total
            if any(counts[k] < n for k, n in lower[arm].items()):
                raise ValueError(arm+' population has insufficient weight on a certified terminal observation')
    c = sum(common.values())
    return {'case_sha256': digest(case), 'whole_tickets_per_arm': w, 'unwitnessed_tickets': missing, 'common_certified_weight': common, 'uncovered_tickets': w - c,
            'absolute_accept_probability_gap_upper': risk.normalized(w - c, w),
            'fair_bit_guess_success_upper': risk.normalized(2*w - c, 2*w),
            'lower_count_evidence': 'external' if pairs is None else 'checked against supplied rows'}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input')
    args = cli.parse_args()
    try:
        out = evaluate(load_json(args.input))
        with risk.decimal_output(out['whole_tickets_per_arm'].bit_length()+1):
            print(json.dumps(out, sort_keys=True, indent=2))
    except (ValueError, OSError) as error:
        cli.exit(1, str(error)+'\n')
