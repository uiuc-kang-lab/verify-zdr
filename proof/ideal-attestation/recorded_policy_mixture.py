#!/usr/bin/env python3
"""Mix seeded application cases after checking public captures for every live acquisition."""
import argparse
import json
from pathlib import Path

import policy_mixture
import replay_recorded_application as recorded
from setup_population_certificate_data import digest, fields, load_json


def evaluate(document, *, max_fair_bits=recorded.application.risk.DEFAULT_MAX_FAIR_BITS):
    def evaluate_seed(entry):
        fields(entry, ('application', 'captures'), 'recorded seed case')
        case, captures = entry['application'], entry['captures']
        if captures is None:
            if type(case) is not dict or case.get('acquisitions') is not None:
                raise ValueError('the recorded policy mixture requires captures for a live acquisition')
            result = recorded.application.evaluate(case, max_fair_bits=max_fair_bits)
        else:
            fields(captures, ('left', 'right'), 'seed public captures')
            result = recorded.evaluate(case, captures['left'], captures['right'], max_fair_bits=max_fair_bits)
        # Bind the complete input for this seed, including its capture metadata.
        return {'case_sha256': digest(entry), 'bound': result['bound']}
    return policy_mixture.evaluate(document, max_fair_bits=max_fair_bits, evaluator=evaluate_seed)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('document', type=Path)
    parser.add_argument('--max-fair-bits', type=int, default=recorded.application.risk.DEFAULT_MAX_FAIR_BITS)
    opts = parser.parse_args()
    try:
        result = evaluate(load_json(opts.document), max_fair_bits=opts.max_fair_bits)
        with recorded.application.risk.decimal_output(result['oriented_guess_total_tickets'].bit_length() + 1):
            print(json.dumps(result, indent=2, sort_keys=True))
    except (ValueError, OSError, OverflowError) as error:
        parser.exit(1, str(error) + '\n')
