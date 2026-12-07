#!/usr/bin/env python3
"""Reprove the selected game and bind its exact resource expression to finite tickets."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

import check_dummy_game as cv
import packet_advantage_instance as instance
import packet_advantage_inputs as risk
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IDEAL = HERE.parent / 'ideal-attestation'
MATH = IDEAL / 'packet_advantage_arithmetic.rs'
MATH_RECEIPT = IDEAL / 'packet_advantage_arithmetic_evidence.json'
MATH_PIN = 'db1d975d780997f78558231c8d32776fcdbff01c2ff604504f52aa01df8fa9a4'
BOUNDARY = ROOT / 'tee/boundary/src/lib.rs'


def positive_game(work, saved):
    game = risk.resources.generate()
    cv.interface(game)
    noise = cv.GAME.noise
    if sha(noise.TOOL) != saved['tool_sha256'] or sha(noise.LIBRARY) != saved['library_sha256']:
        raise ValueError('packet prover or library differs from the pinned receipt')
    model, proof = work / 'game.cv', work / 'proof.txt'
    model.write_text(game)
    capture([noise.TOOL, '-lib', noise.LIBRARY.with_suffix(''), '-o', work, '-oproof', proof, model], work)
    output = proof.read_text()
    queries = noise.require_complete(output, cv.GAME.TARGETS)
    aliases = dict(re.findall(r'^RESULT (time_\d+) = (.+)$', output, re.M))
    if (sorted(queries) != saved['queries_proved'] or queries['bit_secrecy'] != saved['bit_secrecy']
            or any(aliases.get(k) != v for k, v in saved['time_aliases'].items())):
        raise ValueError('fresh packet queries, signed expression or resource aliases differ')
    return {'game_sha256': sha(model), 'queries': sorted(queries), 'time_aliases': len(saved['time_aliases']),
            'expression_sha256': hashlib.sha256(queries['bit_secrecy'].encode()).hexdigest()}


def generated_controls(work, flags, entry, expression):
    cases = [
        ('drop_handshake_coefficient', 'check_0', 'Term{coefficient:2nat', 'Term{coefficient:1nat'),
        ('drop_hashoutput_reciprocal', None, '.push(Term{coefficient:2nat', '.push(Term{coefficient:0nat'),
        ('drop_squared_collision_count', 'check_7', '((4nat,2nat))', '((4nat,1nat))'),
        ('remove_signed_complement', 'bound',
         'signed(guess(y,x,w),guess(x,y,w),w,reported(r.counts,r.nums),r.den),', 'true,'),
    ]
    path = work / 'expression.rs'
    result = {}
    for name, target, before, after in cases:
        if target is None:
            # Locate the group for the reciprocal using the full, frozen leaf list.
            calls, tree = risk.parse_outer(risk.resources.underlying()['bit_secrecy'])
            group = next(i for i, node in enumerate(instance.sums(tree))
                         if risk.terms_for(node, calls)[0][2] == calls.index(risk.RECIPROCAL))
            target = f'check_{group}'
        if target == 'bound':
            if expression.count(before) != 1:
                raise ValueError('changed signed-complement control')
            modified = expression.replace(before, after)
        else:
            pos = expression.index(f'pub open spec fn add_{target[6:]}(')
            end = expression.index('\n', pos)
            line = expression[pos:end]
            if before not in line:
                raise ValueError('changed coefficient control '+target)
            modified = expression[:pos] + line.replace(before, after, 1) + expression[end:]
        path.write_text(modified)
        rc, log = capture([*flags, '--verify-only-module', 'checked_packet_expression',
                           '--verify-function', '*'+target, entry], work, ok=False)
        match = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$', log, re.M)
        if (not rc or not match or 'expression.rs:' not in log
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
                or re.search(r'error\[E|resource limit|rlimit|timed? ?out|internal error', log, re.I)):
            raise ValueError('expected semantic rejection for '+name+'\n'+log)
        result[name] = {'function':target, 'diagnostic':match[1]}
    path.write_text(expression)
    return result


def verify(work, verus):
    saved = risk.resources.underlying()
    parent = json.loads(MATH_RECEIPT.read_bytes())
    if sha(MATH_RECEIPT) != MATH_PIN:
        raise ValueError('changed arithmetic receipt')
    for field in ('parents_sha256', 'inputs_sha256'):
        for path, expected in parent[field].items():
            if sha(ROOT / path) != expected:
                raise ValueError('changed prerequisite '+path)
    for name, expected in parent['tools_sha256'].items():
        if sha(verus.parent / name) != expected:
            raise ValueError('changed verifier '+name)
    cv_dir = work / 'packet'
    cv_dir.mkdir()
    checked = positive_game(cv_dir, saved)
    expression = instance.generate(saved)
    (work/'expression.rs').write_text(expression)
    shutil.copyfile(MATH, work / MATH.name)
    entry = work / 'risk.rs'
    entry.write_text('mod packet_advantage_arithmetic;\npub use packet_advantage_arithmetic::packet_math;\ninclude!("expression.rs");\n')
    base = [verus, '--crate-type', 'lib', '--num-threads', '1', '--triggers-mode', 'silent', '--out-dir', work]
    boundary = strict([*base, '--no-cheating', '--compile', '--crate-name', 'confined_boundary',
                       '--export', work/'boundary.vir', BOUNDARY], work)
    flags = [*base, '--crate-name', 'selected_packet_risk', '--import', f'confined_boundary={work}/boundary.vir',
             '--extern', f'confined_boundary={work}/libconfined_boundary.rlib']
    count = strict([*flags, '--no-cheating', entry], work)
    rejected = generated_controls(work, flags, entry, expression)
    calls, terms = risk.flatten(saved['bit_secrecy'])
    example = risk.template(2, 3, 7)
    example['primitive_upper'] = dict.fromkeys(risk.PRIMITIVES, '1/65536')
    example['hashoutput_cardinality_lower'] = 257
    tests = ROOT / 'tee/release/test_packet_advantage.py'
    capture([sys.executable, '-m', 'unittest', 'discover', '-s', tests.parent, '-p', tests.name, '-q'], work)
    inputs = (Path(__file__).resolve(), Path(risk.__file__), Path(instance.__file__), Path(risk.resources.__file__),
              Path(cv.__file__), tests, MATH, ROOT/'tee/boundary/src/receipt_channel_hybrid.rs')
    return {'packet': checked, 'primitive_calls': len(calls), 'resource_terms': len(terms),
            'outer_variables': list(risk.COUNTS), 'primitive_families': list(risk.PRIMITIVES),
            'generated_statement_sha256': hashlib.sha256(expression.encode()).hexdigest(),
            'strict_boundary':boundary, 'strict_selected_arithmetic':count, 'semantic_controls':rejected,
            'illustrative_rational_case': risk.evaluate(example, 49152),
            'parents_sha256': {str(MATH_RECEIPT.relative_to(ROOT)):MATH_PIN,
                               str(risk.resources.RECEIPT.relative_to(ROOT)):risk.resources.RECEIPT_SHA},
            'inputs_sha256':{str(f.relative_to(ROOT)):sha(f) for f in inputs}, 'tools_sha256':parent['tools_sha256']}


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='selected-packet-risk-') as tmp:
        receipt=verify(Path(tmp),args.verus.resolve())
    print(json.dumps(receipt,indent=2,sort_keys=True))
