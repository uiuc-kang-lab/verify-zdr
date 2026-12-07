#!/usr/bin/env python3
"""Instantiate the hash-output denominator for a full 32-byte packet-game carrier."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_packet_exponent_law as scalar
import packet_advantage_inputs as risk
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARTICLE = HERE / 'packet_hash_carrier.rs'
ARITHMETIC = HERE.parent / 'ideal-attestation/packet_advantage_arithmetic.rs'
PARENT = HERE / 'packet_exponent_law_evidence.json'
PIN = '03f5e5b5e6ae3588a1e312b6ef84570f6c9de640b25dcb007eb830e8ee5f3b6c'
SIZE = 2**256
PORT = '#c_config_initiator'


def check_term(game, expression):
    if (game.count('type hashoutput_t [large,fixed].') != 1
            or game.count('fun hashoutput_to_bitstring(hashoutput_t): bitstring [data].') != 1):
        raise ValueError('different hash-output carrier declaration')
    calls, terms = risk.flatten(expression)
    reciprocal = [(coefficient, [(risk.COUNTS[j], power) for j, power in powers])
                  for coefficient, powers, index in terms if calls[index] == risk.RECIPROCAL]
    if reciprocal != [(2, [(PORT, 1)])]:
        raise ValueError('different hash-output term')
    return {'coefficient': 2, 'count': PORT, 'power': 1, 'leaf': risk.RECIPROCAL}


def selected():
    if sha(PARENT) != PIN:
        raise ValueError('different exponent-law receipt')
    data = json.loads(PARENT.read_bytes())
    packet = risk.resources.underlying()
    if data['game_sha256'] != packet['game_sha256']:
        raise ValueError('different game for scalar and hash assumptions')
    term = check_term(risk.resources.generate(), packet['bit_secrecy'])
    return data, term


def template(epochs, attempts, commands):
    selected()
    document = scalar.conditional_template(epochs, attempts, commands)
    document['hashoutput_cardinality_lower'] = SIZE
    return document


def verify(work, verus):
    data, term = selected()
    for name, pin in data['tools_sha256'].items():
        if sha(verus.parent / name) != pin:
            raise ValueError('different verifier ' + name)
    common = ['--crate-type', 'lib', '--triggers-mode', 'silent', '--num-threads', '1']
    boundary = strict([verus, *common, '--crate-name', 'confined_boundary', '--no-cheating', '--compile',
                       '--export', work/'boundary.vir', '--out-dir', work, scalar.BOUNDARY], work)
    flags = [verus, *common, '--import', f'confined_boundary={work}/boundary.vir',
             '--extern', f'confined_boundary={work}/libconfined_boundary.rlib']
    joined = strict([*flags, '--no-cheating', ARTICLE], work)
    controls = {}
    changed = work / ARTICLE.parent.name / ARTICLE.name
    changed.parent.mkdir()
    (work / ARITHMETIC.parent.name).mkdir()
    shutil.copyfile(ARITHMETIC, work / ARITHMETIC.parent.name / ARITHMETIC.name)
    source = ARTICLE.read_text()
    for label, function, before, after in (
            ('short_carrier', 'width_count', 'nat { 32 }', 'nat { 31 }'),
            ('reverse_hash_arguments', 'hash', 'p.hash(left, right)', 'p.hash(right, left)'),
            ('lose_factor_two', 'contribution', '== 2 * config_queries * scale', '== config_queries * scale')):
        if source.count(before) != 1:
            raise ValueError('changed semantic control ' + label)
        changed.write_text(source.replace(before, after))
        rc, log = capture([*flags, '--verify-root', '--verify-function', function, changed], work, ok=False)
        err = re.search(r'^error: (postcondition not satisfied|assertion failed)$', log, re.M)
        if (not rc or not err or ARTICLE.name+':' not in log
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
                or re.search(r'error\[E|rlimit|timeout|internal error', log, re.I)):
            raise ValueError('expected semantic rejection for '+label+'\n'+log)
        controls[label] = err[1]
    cases = []
    for epochs, attempts, commands, expected in ((0, 3, None, 0), (1, 2, 0, 0), (2, 5, 3, 3), (4, 9, None, 9)):
        doc = template(epochs, attempts, commands)
        # Positive dummy values exercise the full calculator on an explicit fixture.
        unknown = [name for name, value in doc['primitive_upper'].items() if value is None]
        if set(unknown) != {'P_enc', 'P_encctxt', 'P_hash', 'Pprf', 'pPRF_ODH'}:
            raise ValueError('changed unknown primitive families')
        try:
            risk.evaluate(doc, 1)
        except ValueError:
            pass
        else:
            raise ValueError('incomplete template yielded an estimate')
        doc['primitive_upper'].update(dict.fromkeys(unknown, '1/3'))
        report = risk.evaluate(doc, 1)
        numerator = report['contributions'][risk.RECIPROCAL]
        if (doc['domain']['outer_resource_caps'][PORT] != expected
                or numerator * SIZE != 2 * expected * report['common_denominator']):
            raise ValueError('wrong scaled reciprocal in calculator output')
        cases.append({'epochs': epochs, 'attempts': attempts, 'commands': commands, 'hash_numerator_over_size': 2*expected})
    files = [Path(__file__).resolve(), ARTICLE, ARITHMETIC, scalar.BOUNDARY,
             scalar.BOUNDARY.with_name('challenge_sampling.rs'), scalar.BOUNDARY.with_name('noise_nk.rs'),
             Path(risk.__file__), Path(scalar.__file__), Path(risk.resources.__file__)]
    return {'parents_sha256': {str(PARENT.relative_to(ROOT)): PIN},
            'inputs_sha256': {str(p.relative_to(ROOT)): sha(p) for p in files},
            'game_sha256': data['game_sha256'], 'tools_sha256': data['tools_sha256'],
            'output_bytes': 32, 'carrier_cardinality': SIZE, 'signed_term': term,
            'strict_boundary': boundary, 'strict_article': joined,
            'semantic_controls': controls, 'calculator_fixtures': cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    run = modes.add_parser('verify')
    run.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    inputs = modes.add_parser('template', help='assume a uniform clamped exponent and full 32-byte hash carrier')
    inputs.add_argument('--epochs', required=True, type=int)
    inputs.add_argument('--attempts', required=True, type=int)
    inputs.add_argument('--commands', type=int)
    args = parser.parse_args()
    if args.mode == 'template':
        report = template(args.epochs, args.attempts, args.commands)
    else:
        if not args.verus:
            parser.error('source scripts/env.sh or pass --verus')
        with tempfile.TemporaryDirectory(prefix='zdr-packet-hash-') as folder:
            report = verify(Path(folder), args.verus.resolve())
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
