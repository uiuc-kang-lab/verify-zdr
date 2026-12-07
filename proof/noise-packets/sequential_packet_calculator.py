#!/usr/bin/env python3
"""Evaluate the signed packet bounds for a bounded setup sequence and its suffix."""
import argparse
import json
from pathlib import Path

import check_packet_hash_carrier as carrier
import packet_advantage_inputs as risk
import packet_runtime_envelope as runtime
from check_executable_observer import sha

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = HERE.parent / 'ideal-attestation/sequential_query_budget_evidence.json'
RUNTIME = HERE / 'packet_runtime_envelope_evidence.json'
CARRIER = HERE / 'packet_hash_carrier_evidence.json'
PINS = {
    BUDGET: '9c61cf6a3cec83428185f34af4c14a9c78725fc81afd6e6fa8824a76c0c38438',
    RUNTIME: '099f56901acae105ddd9e096bde60679c12b750ff4efe5b3620f3d2b33d5f2bb',
    CARRIER: 'b5a821e13ec889b0ce2cda568994f7a41daeecbaf5754bb96e527b008c681a7b',
}
SCHEMA = 'fv-zdr-sequential-packet-cost-v1'


def limits(epochs, attempts, setup_limit, suffix_rounds):
    for value in (epochs, attempts, setup_limit, suffix_rounds):
        if type(value) is not int or not 0 <= value < 2**64:
            raise ValueError('epochs, attempts and both horizons must be unsigned 64-bit integers')
    traffic_rounds = suffix_rounds if setup_limit else 0
    clients = attempts if epochs else 0
    setup_calls = 1+2*setup_limit if setup_limit else 0
    setup_commands = 2+5*setup_limit if setup_limit else 0
    program = {
        'maximum_scheduler_commands': setup_commands+traffic_rounds,
        'maximum_setup_phase_submissions': setup_calls,
        'maximum_traffic_submissions': min(traffic_rounds, 4*clients+3*epochs),
        'maximum_all_submissions': min(setup_calls+traffic_rounds, 1+4*clients+5*epochs),
        'whole_program_setup_channel_caps': {
            'c_start': min(1, setup_limit+traffic_rounds),
            'c_new_context': min(epochs, setup_limit+traffic_rounds),
            'c_public_prologue': min(epochs, setup_limit+traffic_rounds),
        },
    }
    return traffic_rounds, program


def selected():
    for path, pin in PINS.items():
        if sha(path) != pin:
            raise ValueError('different selected receipt ' + path.name)
    evidence = json.loads(BUDGET.read_bytes())
    packet = risk.resources.underlying()
    if (evidence['selected_game_sha256'] != packet['game_sha256']
            or evidence['signed_field_order'] != list(risk.COUNTS)
            or json.loads(RUNTIME.read_bytes())['time_aliases_sha256'] != risk.digest(packet['time_aliases'])
            or json.loads(CARRIER.read_bytes())['game_sha256'] != packet['game_sha256']):
        raise ValueError('incompatible sequential budget, signed runtime or carrier')
    return evidence


def prepare(kind, epochs, attempts, setup_limit, suffix_rounds, operation_upper=None, adversary_upper=None):
    selected()
    rounds, program = limits(epochs, attempts, setup_limit, suffix_rounds)
    # In this internal calculator invocation only the seven signed traffic fields
    # are projected. The full program has its own independently checked limits.
    if kind == 'risk':
        if operation_upper is not None or adversary_upper is not None:
            raise ValueError('operation costs belong to a runtime template')
        inner = carrier.template(epochs, attempts, rounds)
    elif kind == 'runtime':
        inner = runtime.template(epochs, attempts, rounds, operation_upper, adversary_upper)
    else:
        raise ValueError('unrecognized packet calculator kind')
    domain = {k: v for k,v in inner['domain'].items() if k not in ('budget','schema')}
    domain.update({
        'schema': SCHEMA, 'kind': kind,
        'budget': {'epochs': epochs, 'attempts': attempts, 'setup_limit': setup_limit, 'suffix_rounds': suffix_rounds},
        'program_caps': program,
        'proofs_sha256': {str(p.relative_to(ROOT)): pin for p,pin in PINS.items()},
    })
    return {**inner, 'domain': domain}, inner


def evaluate(document, weight=None):
    try:
        base = document['domain']
        kind = base['kind']
        budget = base['budget']
        expected, inner = prepare(kind, budget['epochs'], budget['attempts'], budget['setup_limit'], budget['suffix_rounds'])
    except (KeyError, TypeError) as error:
        raise ValueError('missing sequential packet domain') from error
    if set(document) != set(expected) or risk.digest(base) != risk.digest(expected['domain']):
        raise ValueError('different full program, signed expression or resource bounds')
    for key in inner:
        if key != 'domain':
            inner[key] = document[key]
    if kind=='risk':
        result = risk.evaluate(inner, weight)
    else:
        if weight is not None:
            raise ValueError('a runtime envelope has no experiment weight')
        result = runtime.evaluate(inner)
    result.update({
        'domain_sha256': risk.digest(base), 'assumptions_sha256': risk.digest(document),
        'program_caps': base['program_caps'],
        'scope': ('Conditional on the stated primitive estimates, carrier, joint game laws and the complete sequential driver costs.'
                  if kind == 'risk' else 'The supplied cost intervals must include the full sequential adversary and all operation sizes at the signed query bounds.'),
    })
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    write = modes.add_parser('template')
    write.add_argument('--kind', choices=['risk', 'runtime'], required=True)
    for name in ('epochs', 'attempts', 'setup-limit', 'suffix-rounds'):
        write.add_argument('--'+name, type=int, required=True)
    write.add_argument('--operation-upper')
    write.add_argument('--adversary-upper')
    run = modes.add_parser('evaluate')
    run.add_argument('assumptions', type=Path)
    run.add_argument('--weight', type=int, help='required for a risk template')
    opts = parser.parse_args()
    try:
        if opts.mode == 'template':
            result, _ = prepare(opts.kind, opts.epochs, opts.attempts, opts.setup_limit, opts.suffix_rounds,
                                opts.operation_upper, opts.adversary_upper)
        else:
            result = evaluate(json.loads(opts.assumptions.read_bytes()), opts.weight)
    except (ValueError, OSError) as error:
        parser.exit(1, str(error)+'\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__=='__main__':
    main()
