#!/usr/bin/env python3
"""Evaluate a common pre-interaction policy distribution on finite application cases."""
import argparse
import json
from math import lcm
from pathlib import Path

import replay_application_bound as application
from setup_population_certificate_data import array, exact_json, fields, load_json, natural

SCHEMA = 'fv-zdr-conditional-policy-mixture-v1'


def _positive(entries, payload):
    labels = set()
    for entry in array(entries, 'seeds'):
        if type(entry) is dict and payload not in entry:
            fields(entry, ('seed', 'weight'), 'seed')
        else:
            fields(entry, ('seed', 'weight', payload), 'seed')
        label, mass = entry['seed'], natural(entry['weight'], 'seed weight')
        if type(label) is not str or label in labels:
            raise ValueError('seed labels must be distinct strings')
        labels.add(label)
        item = entry.get(payload)
        if mass == 0:
            if item is not None:
                raise ValueError('a zero-weight seed uses an omitted or null '+payload)
        elif item is None:
            raise ValueError('a positive seed requires a conditional '+payload)
        else:
            yield label, mass, item


def compose_reports(entries):
    """Combine already evaluated conditional reports, whose provenance is supplied by the caller."""
    exact_json(entries)
    records = []
    common = 1
    for label, mass, report in _positive(entries, 'report'):
        if type(report) is not dict or type(report.get('bound')) is not dict:
            raise ValueError('expected a conditional application report')
        digest = report.get('case_sha256')
        if type(digest) is not str or len(digest)!=64 or any(c not in '0123456789abcdef' for c in digest):
            raise ValueError('expected a conditional case SHA-256 digest')
        bound = report['bound']
        den = natural(bound.get('weight_per_arm'), 'conditional tickets')
        cost = natural(bound.get('absolute_gap_tickets_upper'), 'conditional cost')
        if den == 0:
            raise ValueError('a positive seed requires positive conditional ticket weight')
        if cost > den:
            raise ValueError('a clipped conditional cost exceeds its ticket weight')
        common = lcm(common, den)
        records.append(dict(seed=label, seed_weight=mass, conditional_tickets=den, conditional_cost=cost,
                            case_sha256=digest))
    seed_weight = sum(row['seed_weight'] for row in records)
    total = common * seed_weight
    gap = 0
    for row in records:
        row['ticket_factor'] = row['seed_weight'] * (common // row['conditional_tickets'])
        gap += row['ticket_factor'] * row['conditional_cost']
    return dict(schema=SCHEMA, positive_seeds=records, common_multiple=common, seed_weight=seed_weight,
                weight_per_arm=total, absolute_gap_tickets_upper=gap, oriented_guess_correct_tickets_upper=total+gap,
                oriented_guess_total_tickets=2*total, absolute_accept_probability_gap_upper=application.risk.normalized(gap,total),
                fair_bit_guess_success_upper=application.risk.normalized(total+gap,2*total))


def evaluate(document, *, max_fair_bits=application.risk.DEFAULT_MAX_FAIR_BITS, evaluator=None):
    """Evaluate complete per-policy cases, optionally using a caller's case -> report checker."""
    exact_json(document)
    fields(document, ('schema', 'seeds'), 'policy mixture')
    if document['schema'] != SCHEMA:
        raise ValueError('unknown policy mixture schema')
    if evaluator is None:
        def evaluator(case):
            return application.evaluate(case, max_fair_bits=max_fair_bits)
    entries = [dict(seed=k, weight=m, report=evaluator(case)) for k,m,case in _positive(document['seeds'], 'case')]
    return compose_reports(entries)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('--max-fair-bits', type=int, default=application.risk.DEFAULT_MAX_FAIR_BITS)
    args = parser.parse_args()
    try:
        result = evaluate(load_json(args.case), max_fair_bits=args.max_fair_bits)
        with application.risk.decimal_output(max(1, result['oriented_guess_total_tickets'].bit_length()+1)):
            print(json.dumps(result, sort_keys=True, indent=2))
    except (OSError, ValueError, OverflowError) as err:
        parser.exit(1, str(err)+'\n')
