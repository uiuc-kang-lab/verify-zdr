#!/usr/bin/env python3
"""Check the two scalar-collision terms for the selected clamped exponent law."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from check_executable_observer import capture, sha, strict
import packet_advantage_inputs as risk

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARTICLE = HERE / 'packet_exponent_law.rs'
BOUNDARY = ROOT / 'tee/boundary/src/lib.rs'
PARENT = HERE / 'packet_advantage_bound_evidence.json'
PIN = '6b051f9173000e6a8e2baba35617d8eac1ab6ab0c89763d7741ddf399695b981'
LIBRARY = ROOT / '.tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl'
POINT = 'Pcoll1rand'
PAIR = 'Pcoll2rand'
DENOMINATOR = 2**251

CONTROLS = {
    'wrap_at_curve_order': ('encode', '(8*(size()+i)) % modulus()', '(8*(size()+i)) % scalar::order()'),
    'admit_another_residue': ('decode', 'e%8==0', 'e%4==0'),
    'discard_removed_bits': ('raw_forward', 'bytes::restore(scalar::encode(i),removed)',
                             'bytes::restore(scalar::encode(i),0u8)'),
    'count_reflected_exponents': ('diagonal_reverse', 'exponent(t/size())==exponent(t%size())',
                                  'exponent(t/size())==exponent(t%size()) || t/size()+t%size()==scalar::offset()'),
}


def domain():
    packet = risk.resources.underlying()
    if sha(PARENT) != PIN or sha(LIBRARY) != packet['library_sha256']:
        raise ValueError('changed packet bound or computational library')
    if json.loads(PARENT.read_bytes())['packet']['game_sha256'] != packet['game_sha256']:
        raise ValueError('changed packet process')
    calls, _ = risk.flatten(packet['bit_secrecy'])
    selected = [call for call in calls if call.startswith((POINT+'(', PAIR+'('))]
    if set(selected) != {POINT+'(Z_t)', PAIR+'(Z_t)'} or len(selected) != 2:
        raise ValueError('different collision call domain')
    if not re.search(r'expand\s+DH_X25519_expth\(\s*(?:\(\*.*?\*\)\s*)?G_t,\s*(?:\(\*.*?\*\)\s*)?Z_t,',
                     risk.resources.generate(), re.S):
        raise ValueError('different exponent sampler')
    lib = ' '.join(LIBRARY.read_text().split())
    for excerpt in ("Random choices in Zth are done by choosing uniformly in { kn | n \\in [n_min,n_max], n prime to qq' }",
                    "q' = 2^{253} - 9 - 2\\delta", "n_min = 2^{251}, n_max = 2^{252}-1"):
        if excerpt not in lib:
            raise ValueError('different declared X25519 parameters')
    return sorted(selected), packet


def conditional_template(epochs, attempts, commands):
    domain()
    document = risk.template(epochs, attempts, commands)
    for name in (POINT, PAIR):
        document['primitive_upper'][name] = f'1/{DENOMINATOR}'
    return document


def verify(work, verus):
    calls, packet = domain()
    parent = json.loads(PARENT.read_bytes())
    pins = parent['tools_sha256']
    for name, pin in pins.items():
        if sha(verus.parent / name) != pin:
            raise ValueError('different verifier '+name)
    common = ['--crate-type', 'lib', '--triggers-mode', 'silent', '--num-threads', '1']
    boundary = strict([verus, *common, '--crate-name', 'confined_boundary', '--no-cheating', '--compile',
                       '--export', work/'boundary.vir', '--out-dir', work, BOUNDARY], work)
    flags = [verus, *common, '--import', f'confined_boundary={work}/boundary.vir',
             '--extern', f'confined_boundary={work}/libconfined_boundary.rlib']
    joined = strict([*flags, '--no-cheating', ARTICLE], work)
    source = ARTICLE.read_text()
    target = work / ARTICLE.name
    controls = {}
    for label, (function, before, after) in CONTROLS.items():
        if source.count(before) != 1:
            raise ValueError('changed control '+label)
        target.write_text(source.replace(before, after))
        rc, log = capture([*flags, '--verify-root', '--verify-function', '*'+function, target], work, ok=False)
        error = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$', log, re.M)
        if (not rc or not error or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
                or ARTICLE.name+':' not in log or re.search(r'error\[E|rlimit|timeout|internal error', log, re.I)):
            raise ValueError('expected semantic rejection for '+label+'\n'+log)
        controls[label] = {'function': function, 'diagnostic': error[1]}
    template = conditional_template(1, 1, None)
    estimates = template['primitive_upper']
    fixed = {name: value for name, value in estimates.items() if value is not None}
    if set(fixed) != {POINT, PAIR} or template['hashoutput_cardinality_lower'] is not None:
        raise ValueError('template filled an unrelated assumption')
    try:
        risk.evaluate(template, 64)
    except ValueError:
        pass
    else:
        raise ValueError('incomplete template yielded a deployment estimate')
    files = [Path(__file__).resolve(), ARTICLE, Path(risk.__file__), Path(risk.resources.__file__), BOUNDARY,
             *(BOUNDARY.with_name(n+'.rs') for n in ('noise_encoding', 'public_key_sampling', 'entropy_clamping'))]
    return {
        'parents_sha256': {str(PARENT.relative_to(ROOT)): PIN}, 'inputs_sha256': {str(p.relative_to(ROOT)): sha(p) for p in files},
        'tools_sha256': pins, 'library_sha256': packet['library_sha256'], 'game_sha256': packet['game_sha256'],
        'exact_collision_calls': calls, 'conditional_upper': fixed,
        'strict_boundary': boundary, 'strict_exponent_law': joined, 'semantic_controls': controls,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    run = modes.add_parser('verify')
    run.add_argument('--verus', default=os.environ.get('ZDR_VERUS'), type=Path)
    template = modes.add_parser('template', help='assume the stated uniform clamped scalar law')
    template.add_argument('--epochs', required=True, type=int)
    template.add_argument('--attempts', required=True, type=int)
    template.add_argument('--commands', type=int)
    args = parser.parse_args()
    if args.mode == 'template':
        report = conditional_template(args.epochs, args.attempts, args.commands)
    else:
        if not args.verus:
            parser.error('source scripts/env.sh or pass --verus')
        with tempfile.TemporaryDirectory(prefix='zdr-exponent-law-') as folder:
            report = verify(Path(folder), args.verus.resolve())
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
