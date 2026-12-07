#!/usr/bin/env python3
"""Bound the full application's acceptance gap from exact closed public-history masses."""
import argparse
from collections import Counter
import json

import replay_application_bound as application
import measured_prefix_kernel as kernel
from setup_population_certificate_data import array, canonical, digest, exact_json, fields, load_json, natural


def evaluate_tables(tables):
    """Consume both exact public marginals in a common original ticket unit."""
    fields(tables, ('left', 'right'), 'public endpoint laws')
    exact_json(tables)
    gate = {}
    totals, counts = {}, {}
    for arm in ('left', 'right'):
        total = 0
        closed = Counter()
        for row in array(tables[arm], arm + ' public endpoints'):
            fields(row, ('history', 'handoff', 'weight'), 'public endpoint')
            h = canonical(array(row['history'], 'complete public history'))
            weight = natural(row['weight'], 'public endpoint weight')
            opened = row['handoff']
            if type(opened) is not bool:
                raise ValueError('handoff must be a boolean')
            if weight:
                if gate.setdefault(h, opened) != opened:
                    raise ValueError('conflicting handoff decisions on the same public history')
                if not opened:
                    closed[h] += weight
            total += weight
        totals[arm], counts[arm] = total, closed
    total = totals['left']
    if total != totals['right']:
        raise ValueError('public endpoint laws require equal total weight in common units')
    overlap = sum((counts['left'] & counts['right']).values())
    unmatched = total - overlap
    return {'original_weight_per_arm': total, 'closed_public_overlap': overlap,
            'uncovered_weight_per_arm': unmatched,
            'absolute_accept_probability_gap_upper': application.risk.normalized(unmatched, total),
            'fair_bit_guess_success_upper': application.risk.normalized(total + unmatched, 2 * total)}


def evaluate_kernel(measurement):
    """Derive both endpoint projections on the actual columns, including after divergence."""
    result = kernel.evaluate(measurement, project=False)
    gates = {canonical(r['history']): r['handoff'] for r in measurement['gate']}
    tables = {arm: [{'history': r['history'], 'weight': r['weight'], 'handoff': gates[canonical(r['history'])]}
                    for r in rows] for arm, rows in result['actual'].items()}
    return dict(evaluate_tables(tables), measurement_sha256=digest(measurement),
                matched_closed_joint_tickets=result['matched_closed'], joint_first_difference=result['first_difference'])


def evaluate_case(case, *, max_fair_bits=application.risk.DEFAULT_MAX_FAIR_BITS):
    """Take the tighter theorem on the very same measured prefix and suffix horizon."""
    full = application.evaluate(case, max_fair_bits=max_fair_bits)
    closed = evaluate_kernel(case['measurement'])
    bound = full['bound']
    total = closed['original_weight_per_arm']
    tapes = bound['fair_suffix_tapes']
    if full['measurement_sha256'] != closed['measurement_sha256'] or bound['weight_per_arm'] != total * tapes:
        raise ValueError('the two application bounds use different experiments or ticket units')
    weight = bound['weight_per_arm']
    gap = min(bound['absolute_gap_tickets_upper'], closed['uncovered_weight_per_arm'] * tapes)
    return {'case_sha256': full['case_sha256'], 'closed_public': closed, 'packet_and_setup_gap_upper': bound['absolute_accept_probability_gap_upper'],
            'fair_suffix_tapes': tapes, 'absolute_accept_probability_gap_upper': application.risk.normalized(gap, weight),
            'fair_bit_guess_success_upper': application.risk.normalized(weight + gap, 2 * weight)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', choices=('kernel', 'tables', 'case'))
    parser.add_argument('input', help='exact prefix kernel, pair of public endpoint laws, or complete application case')
    args = parser.parse_args()
    try:
        run = {'kernel': evaluate_kernel, 'tables': evaluate_tables, 'case': evaluate_case}[args.source]
        result = run(load_json(args.input))
        closed = result.get('closed_public', result)
        bits = max(closed['original_weight_per_arm'].bit_length(), result.get('fair_suffix_tapes', 1).bit_length())
        with application.risk.decimal_output(bits + 1):
            print(json.dumps(result, sort_keys=True, indent=2))
    except (ValueError, OSError) as error:
        parser.exit(1, str(error) + '\n')
