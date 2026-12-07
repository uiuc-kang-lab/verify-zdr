#!/usr/bin/env python3
"""Reconstruct a conditional application bound from one finite prefix and two acquisition populations."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import sys

import measured_prefix_kernel as kernel
import setup_population_certificate as certificate
from setup_population_certificate_data import canonical, digest, exact_json, fields, load_json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'noise-packets'))
import application_risk_calculator as risk

SCHEMA = 'fv-zdr-measured-application-case-v1'
SIDES = ('left', 'right')


def public_overlap(actual, gates):
    counts = {}
    for arm, rows in actual.items():
        by_history = Counter()
        for row in rows:
            history = canonical(row['history'])
            by_history[gates[history], history] += row['weight']
        counts[arm] = by_history
    common = counts['left'] & counts['right']
    return {key: sum(w for (opened, _), w in common.items() if opened == route)
            for key, route in (('open', True), ('closed', False))}


def common_acquisition(populations, rounds, gate_by_history):
    # D::Format and D::Script are shared across both signed orientations.
    # Here we can check the format's functional behavior on the supplied rows.
    gates = dict(gate_by_history)
    labels = {}
    prefixes, policy_stops, requested = {}, set(), set()
    for population in populations:
        for side in SIDES:
            for row in population[side]:
                history = canonical(row['history'])
                if gates.setdefault(history, row['handoff']) != row['handoff']:
                    raise ValueError('the same public history has different handoff decisions')
                if side == 'left':
                    prefix_id = 0
                    for attempt in row['attempts']:
                        requested.add(prefix_id)
                        edge = prefix_id, canonical(attempt)
                        prefix_id = prefixes.setdefault(edge, len(prefixes) + 1)
                    if row['end'] == 'Policy':
                        policy_stops.add(prefix_id)
                    transcript = prefix_id, row['end']
                    if labels.setdefault(transcript, history) != history:
                        raise ValueError('the same acquired transcript has different public labels')
                    if row['weight'] and row['handoff'] and len(row['residual']['words']) < rounds:
                        raise ValueError('open acquisition has too few retained words for the suffix')

    if requested & policy_stops:
        raise ValueError('the shared acquisition policy both stops and continues at the same history')


def evaluate(case, *, max_fair_bits=risk.DEFAULT_MAX_FAIR_BITS):
    fields(case, ('schema', 'application', 'measurement', 'acquisitions'), 'measured application case')
    exact_json(case)
    if case['schema'] != SCHEMA:
        raise ValueError('unknown measured application schema')
    app = deepcopy(case['application'])
    fields(app, ('schema', 'horizon', 'prefix', 'arms', 'packet'), 'application')
    if app['prefix'] is not None:
        raise ValueError('the measured replay supplies the prefix counts')
    horizon = app['horizon']
    risk.validate_horizon(horizon)
    bits = horizon['suffix_rounds'] * horizon['bits_per_round']
    if bits > risk.natural(max_fair_bits, 'max_fair_bits'):
        raise ValueError('exact suffix tape count exceeds max_fair_bits')
    with risk.decimal_output(bits + 1):
        return reconstruct(case, app, horizon, bits, max_fair_bits)


def reconstruct(case, app, horizon, bits, max_fair_bits):
    acquisitions = case['acquisitions']
    modes = False
    if acquisitions is not None:
        fields(acquisitions, SIDES, 'acquisitions')
        modes = {}
        for arm in SIDES:
            proof = acquisitions[arm]
            fields(proof, ('population', 'certificate'), arm + ' acquisition')
            population = proof['population']
            certificate.validate(population)
            if (population['limit'], population['suffix_bits']) != (horizon['setup_limit'], bits):
                raise ValueError('acquisition has a different setup horizon or suffix bit count')
            modes[arm] = population['strict']

    prefix = kernel.evaluate(case['measurement'], strict=modes)
    app['prefix'] = {key: prefix[key] for key in ('total', 'matched_open', 'bad')}
    arm_checks = {}
    summaries = {}
    gates = {canonical(row['history']): row['handoff'] for row in case['measurement']['gate']}
    overlap = public_overlap(prefix['actual'], gates)
    if prefix['matched_open'] > overlap['open'] or prefix['matched_closed'] > overlap['closed']:
        raise ValueError('matched prefix mass exceeds the measured public history overlap')
    if prefix['matched_open']:
        if acquisitions is None:
            raise ValueError('positive matched handoff mass requires both acquisition populations')
        common_acquisition([acquisitions[s]['population'] for s in SIDES], horizon['suffix_rounds'], gates)
        for arm in SIDES:
            population = acquisitions[arm]['population']
            kernel.verify_right(prefix, arm, population['right'], strict=modes[arm])
            witness = acquisitions[arm]['certificate']
            if witness is None:
                witness = certificate.construct(population)
            report = certificate.replay(population, witness)
            arm_checks[arm] = dict(report, population_sha256=digest(population), certificate_sha256=digest(witness))
            summaries[arm] = dict(total=report['total_weight'], scale=report['scale'],
                                  public_first=report['refined_public'], residual=report['refined_residual'],
                                  setup_limit=population['limit'], suffix_bits=population['suffix_bits'], strict=modes[arm])
    elif acquisitions is not None or app['arms'] is not None or app['packet'] is not None:
        raise ValueError('zero matched handoff uses null acquisitions, arms and packet inputs')
    result = risk.evaluate_with_setup(app, summaries.get('left'), summaries.get('right'), max_fair_bits=max_fair_bits)
    for arm, check in arm_checks.items():
        if result['arms'][arm]['setup_allowance'] != check['budget']:
            raise ValueError('certificate and final theorem use different setup allowances')
    return {'case_sha256': digest(case), 'measurement_sha256': digest(case['measurement']),
            'first_difference': prefix['first_difference'], 'public_history_overlap': overlap,
            'acquisitions': arm_checks, 'bound': result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('--max-fair-bits', type=int, default=risk.DEFAULT_MAX_FAIR_BITS)
    opts = parser.parse_args()
    try:
        result = evaluate(load_json(opts.case), max_fair_bits=opts.max_fair_bits)
        output_bits = max(result['bound']['weight_per_arm'].bit_length(), result['bound']['fair_suffix_tapes'].bit_length())
        with risk.decimal_output(output_bits + 1):
            print(json.dumps(result, indent=2, sort_keys=True))
    except (ValueError, OSError, OverflowError) as error:
        parser.exit(1, str(error) + '\n')


if __name__ == '__main__':
    main()
