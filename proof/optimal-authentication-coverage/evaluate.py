#!/usr/bin/env python3
"""Find and certify an optimal association for the two-law authentication bound."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / 'application-authentication-coverage/evaluate.py'))
check = BASE['check']


def populations(law):
    keys = {'schema', 'budget', 'game_sha256', 'native', 'game'}
    check(isinstance(law, dict) and set(law) in (keys, keys | {'association'}), 'invalid marginal document')
    check(type(law['schema']) is int and law['schema'] == 1, 'invalid marginal schema')
    check(isinstance(law['native'], list) and isinstance(law['game'], list), 'invalid populations')
    ns = list(map(BASE['native_row'], law['native']))
    gs = list(map(BASE['game_row'], law['game']))
    a = sum(row['weight'] for row in ns)
    b = sum(row['weight'] for row in gs)
    check(a > 0 and b > 0, 'both populations need positive weight')
    return ns, gs, a, b


def construct(law):
    ns, gs, a, b = populations(law)
    rows_by_history = defaultdict(list)
    columns_by_history = defaultdict(list)
    flexible = []
    for i, row in enumerate(ns):
        if not row['selected'] or row['censored'] or row['other']:
            continue
        histories = row['histories']
        if not histories:
            flexible.append(i)
        elif all(history == histories[0] for history in histories):
            rows_by_history[tuple(histories[0])].append(i)
    for j, column in enumerate(gs):
        columns_by_history[tuple(column['events'])].append(j)

    supply = [row['weight'] * b for row in ns]
    capacity = [column['weight'] * a for column in gs]
    edges = []

    def allocate(rows, columns):
        left = right = 0
        while left < len(rows) and right < len(columns):
            i, j = rows[left], columns[right]
            amount = min(supply[i], capacity[j])
            if amount:
                edges.append({'native': i, 'game': j, 'mass': amount})
                supply[i] -= amount
                capacity[j] -= amount
            if supply[i] == 0:
                left += 1
            if capacity[j] == 0:
                right += 1

    left_cut = flexible.copy()
    right_cut = []
    for history, rows in rows_by_history.items():
        columns = columns_by_history[history]
        if sum(supply[i] for i in rows) <= sum(capacity[j] for j in columns):
            left_cut.extend(rows)
        else:
            right_cut.extend(columns)
        allocate(rows, columns)
    allocate(flexible, range(len(gs)))
    if not any(capacity):
        left_cut = []
        right_cut = list(range(len(gs)))
    return {'association': edges, 'native_cut': sorted(left_cut), 'game_cut': sorted(right_cut)}


def certify(law, response, request, certificate):
    """Independently check the primal association, the dual cover and their equality."""
    ns, gs, a, b = populations(law)
    BASE['fields'](certificate, ('association', 'native_cut', 'game_cut'), 'invalid optimality certificate')

    def mask(key, size):
        indices = certificate[key]
        check(isinstance(indices, list) and all(BASE['natural'](i) and i < size for i in indices),
              'invalid cut index')
        check(len(set(indices)) == len(indices), 'duplicate cut index')
        return set(indices)

    left, right = mask('native_cut', len(ns)), mask('game_cut', len(gs))
    for i, row in enumerate(ns):
        if i in left or not row['selected'] or row['censored'] or row['other']:
            continue
        for j, column in enumerate(gs):
            if j not in right and all(seq == column['events'] for seq in row['histories']):
                raise ValueError('eligible edge missing from cut')
    price = sum(ns[i]['weight'] * b for i in left) + sum(gs[j]['weight'] * a for j in right)
    evaluated = BASE['evaluate']({**law, 'association': certificate['association']}, response, request)
    credit = evaluated['matched_grid_mass'] - evaluated['covered_other_send_grid_mass']
    check(credit == price, 'association credit does not attain certified cut')
    residual = evaluated['unmatched_selected_grid_mass'] + evaluated['covered_other_send_grid_mass']
    check(residual == evaluated['selected_native_weight'] * b - credit, 'incorrect residual accounting')
    return {'credit_grid_mass': credit, 'cut_price': price, 'minimum_residual_grid_mass': residual,
            'bound': evaluated}


def evaluate(law, response, request):
    previous = BASE['evaluate'](law, response, request) if 'association' in law else None
    certificate = construct(law)
    result = certify(law, response, request, certificate)
    out = {'certificate': certificate, **result}
    if previous is not None:
        old = previous['unmatched_selected_grid_mass'] + previous['covered_other_send_grid_mass']
        check(old >= result['minimum_residual_grid_mass'], 'given flow beat certified cut')
        out['supplied_residual_grid_mass'] = old
        out['supplied_ticket_upper'] = previous['native_failure_tickets_upper']
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('law','response','request'):
        parser.add_argument(key,type=Path)
    parser.add_argument('--certificate', type=Path,
                        help='verify an independently supplied association and cut')
    args = parser.parse_args()
    try:
        inputs = [json.loads(p.read_bytes()) for p in (args.law,args.response,args.request)]
        if args.certificate:
            result = certify(*inputs,json.loads(args.certificate.read_bytes()))
        else:
            result = evaluate(*inputs)
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.exit(1, str(error)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))
