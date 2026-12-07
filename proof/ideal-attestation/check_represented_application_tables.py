#!/usr/bin/env python3
"""Check the finite application evaluator on lossless row splits, merges and masks."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path

import check_application_bound as original
import replay_application_bound as app

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def repeat_rows(rows):
    # Finite original unit tickets, in a different order and with an ignored occurrence.
    unit = [{**row, 'weight': 1} for row in reversed(rows) for _ in range(row['weight'])]
    return unit + [{**rows[-1], 'weight': 0}]


def check():
    case = original.case()
    # Select a different closed-state component in one acquired arm. The measured
    # arm is still exactly the original transition law with the original extraction.
    closed = case['acquisitions']['left']['population']['left'][-1]
    assert not closed['handoff']
    closed['residual'] = {**closed['residual'], 'challenger': 'other closed state'}
    results = {}
    for strict in (False, True):
        compact = deepcopy(case)
        compact['acquisitions']['left']['population']['strict'] = strict
        expanded = deepcopy(compact)
        for data in expanded['acquisitions'].values():
            pop = data['population']
            for role in ('left', 'right'):
                pop[role] = repeat_rows(pop[role])
            data['certificate'] = app.certificate.construct(pop)
        before, after = app.evaluate(compact), app.evaluate(expanded)
        for arm in ('left', 'right'):
            # Tables and witness occurrence indices changed, including measured rows.
            a, b = [x['acquisitions'][arm] for x in (before, after)]
            assert a['population_sha256'] != b['population_sha256']
            assert a['certificate_sha256'] != b['certificate_sha256']
            for field in ('budget', 'total_weight', 'refined_public', 'refined_residual', 'scale'):
                assert a[field] == b[field]
        assert before['bound'] == after['bound']
        result = before['bound']
        assert result['arms']['left']['setup_allowance'] == (16 if strict else 4)
        assert result['absolute_gap_tickets_upper'] == (35 if strict else 23)
        results['strict' if strict else 'scoped'] = result['absolute_accept_probability_gap_upper']

    # Equal total weights and public histories still require the live challenger,
    # snapshot and ordered remaining words of each positive measured endpoint.
    errors = {}
    for field, value in (('snapshot', 'wrong slot'), ('challenger', 'different challenger'), ('words', [23, 17])):
        d = deepcopy(case)
        row = d['acquisitions']['right']['population']['right'][0]
        row['residual'][field] = value
        try:
            app.evaluate(d)
        except ValueError as exc:
            if 'measured right endpoint measure' not in str(exc):
                raise
            errors[field] = str(exc)
        else:
            raise ValueError('accepted different live '+field)

    def pins(paths):
        return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    return {'parents_sha256': pins([HERE/'application_bound_evidence.json', HERE/'represented_setup_evidence.json']),
            'inputs_sha256': pins([Path(__file__).resolve(), Path(original.__file__), Path(app.__file__)]),
            'gap_by_closed_state_comparison': results, 'input_controls': errors}


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
