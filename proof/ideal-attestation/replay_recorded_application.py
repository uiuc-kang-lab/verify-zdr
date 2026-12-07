#!/usr/bin/env python3
"""Compare both acquired public populations with captured records and replay the finite application bound."""
import argparse
from collections import Counter
import json
import re
from pathlib import Path

import replay_application_bound as application
from setup_population_certificate_data import array, canonical, digest, exact_json, fields, load_json, natural

PUBLIC = ('attempts', 'end', 'history', 'handoff')


def masses(rows):
    result = Counter()
    for row in rows:
        weight = natural(row['weight'], 'public record weight')
        if weight:
            key = canonical([row[k] for k in PUBLIC])
            result[key] += weight
    return result


def observed_policy(captures):
    """Check the requests/stop decisions of the fixed public policy on visited histories."""
    prefixes, choices = {}, {}
    for capture in captures:
        for row in capture['rows']:
            if row['weight'] == 0:
                continue
            prefix = 0
            for i, attempt in enumerate(row['attempts']):
                fields(attempt, ('request', 'result', 'offer', 'orders', 'packets'), 'captured attempt')
                status = natural(attempt['result'], 'public result tag')
                last_failure = row['end'] == 'Terminal' and i == len(row['attempts']) - 1
                if status > 18 or (status != 18) != last_failure:
                    raise ValueError('captured attempt status contradicts the acquisition stop reason')
                if (attempt['offer'] is not None) != (status >= 14):
                    raise ValueError('captured offer presence contradicts the public result tag')
                request = attempt['request']
                fields(request, ('challenge', 'deployment', 'request', 'response'), 'captured request')
                choice = canonical(request)
                if choices.setdefault(prefix, choice) != choice:
                    raise ValueError('the fixed public policy chooses different requests at the same history')
                edge = prefix, canonical(attempt)
                prefix = prefixes.setdefault(edge, len(prefixes) + 1)
            if row['end'] == 'Policy' and choices.setdefault(prefix, None) is not None:
                raise ValueError('the fixed public policy both stops and requests at the same history')
    return len(choices)


def audit(acquired_rows, capture):
    fields(capture, ('version', 'label_codec', 'scope', 'rows'), 'public export')
    exact_json(capture)
    if natural(capture['version'], 'capture version') != 1:
        raise ValueError('unknown public export version')
    if type(capture['label_codec']) is not str or not capture['label_codec']:
        raise ValueError('public export needs a label codec identifier')
    if type(capture['scope']) is not str:
        raise ValueError('public export scope must be text')
    for row in array(capture['rows'], 'captured rows'):
        fields(row, (*PUBLIC, 'weight'), 'captured public row')
        if type(row['handoff']) is not bool or row['end'] not in ('Limit', 'Policy', 'Terminal'):
            raise ValueError('captured public row has an invalid end reason or handoff')
        array(row['attempts'], 'captured public attempts')
        label = array(row['history'], 'captured public label')
        if capture['label_codec'] == 'u16-be' and any(type(v) is not str or not re.fullmatch('[0-9a-f]{4}', v) for v in label):
            raise ValueError('captured u16 label must contain two-byte lowercase hex items')
    counts = masses(capture['rows'])
    if counts != masses(acquired_rows):
        raise ValueError('weighted acquired public records differ from the supplied capture')
    return {'public_records_sha256': digest(capture), 'label_codec': capture['label_codec'],
            'source_scope': capture['scope'], 'weight': sum(counts.values()), 'distinct_public_records': len(counts),
            'attempt_length_mismatch_weight': sum(row['weight'] for row in capture['rows']
                                                  if len(row['attempts']) != len(row['history']))}


def evaluate(case, left, right, *, max_fair_bits=application.risk.DEFAULT_MAX_FAIR_BITS):
    if type(case) is not dict or type(case.get('acquisitions')) is not dict:
        raise ValueError('public acquisition comparison requires a case with acquired populations')
    checks = {}
    for arm, capture in (('left', left), ('right', right)):
        try:
            population = case['acquisitions'][arm]['population']
        except (KeyError, TypeError) as error:
            raise ValueError('missing acquired population in '+arm) from error
        application.certificate.validate(population)
        checks[arm] = audit(population['left'], capture)
    if checks['left']['label_codec'] != checks['right']['label_codec']:
        raise ValueError('the two public captures use different label encodings')
    choices = observed_policy((left, right))
    result = application.evaluate(case, max_fair_bits=max_fair_bits)
    for arm, check in checks.items():
        witness = result['acquisitions'][arm]
        # A matching End requires equal labels. The measured decoder consumes one
        # event per attempt, so a different acquired attempt count forces a prior
        # public mismatch even if the two endpoint labels happen to agree.
        if witness['refined_public'] < witness['scale'] * check['attempt_length_mismatch_weight']:
            raise ValueError('public loss misses acquired attempts incompatible with the measured framing')
    result['reached_policy_decisions'] = choices
    result['acquired_public_records'] = checks
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('device_public', type=Path)
    parser.add_argument('reference_public', type=Path)
    parser.add_argument('--max-fair-bits', type=int, default=application.risk.DEFAULT_MAX_FAIR_BITS)
    args = parser.parse_args()
    try:
        result = evaluate(load_json(args.case), load_json(args.device_public),
                          load_json(args.reference_public), max_fair_bits=args.max_fair_bits)
        bits = max(result['bound']['weight_per_arm'].bit_length(), result['bound']['fair_suffix_tapes'].bit_length())
        with application.risk.decimal_output(bits + 1):
            print(json.dumps(result, sort_keys=True, indent=2))
    except (OSError, ValueError, OverflowError) as exc:
        parser.exit(1, str(exc) + '\n')
