#!/usr/bin/env python3
"""Verify the retained-ticket theorem against the original client and issuer population."""
import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAF = Path('proof/fresh-responder-tickets')
RESPONDER = Path('proof/fresh-issuer-responder')
COVERAGE = Path('proof/fresh-issuer-coverage')
PARENTS = {
    str(RESPONDER / 'evidence.json'): 'e263c15fe6a189e6685ce866e1e2c13501e4717f737e64c8214c90b650940c8b',
    str(COVERAGE / 'evidence.json'): '73d41be81097b387dff6f364ec74c70143f45e82701aea8bf35fcbe405254732',
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def worked_threshold(root):
    calc = load_module(root / COVERAGE / 'examples.py', 'coverage_examples')
    k = calc.minimum(5, 4, 17, Fraction(1, 10), 2, 1)
    # Hypothetical classes for nine previously credited tickets in that example.
    bounds = {'unmatched': 2, 'earlier_only': 1, 'stopped_current': 2}
    lower = max(0, k - sum(bounds.values()))
    if (k, lower) != (9, 4):
        raise ValueError('original example has a different threshold')
    return {'credited_minimum': k, 'allowances': bounds, 'retained_minimum': lower,
            'deployment_rates': None}

CONTROLS = [
    ('count_stopped_as_retained', 'preference',
     'else if stopped { Bucket::Stopped }', 'else if stopped { Bucket::Retained }'),
    ('count_a_weighted_row_once', 'contribution',
     'retained: if b is Retained { w }', 'retained: if b is Retained { 1 }'),
    ('omit_the_unmatched_allowance', 'retained_floor',
     '(k-u-b-s) as nat', '(k-b-s) as nat'),
]

def verify(root, verus):
    for name, expected in PARENTS.items():
        if sha(root / name) != expected:
            raise ValueError(f'different predecessor receipt at {name}')
    parent = json.loads((root / RESPONDER / 'evidence.json').read_bytes())
    coverage = json.loads((root / COVERAGE / 'evidence.json').read_bytes())
    for article in (parent, coverage):
        for name, expected in article['inputs_sha256'].items():
            if sha(root / name) != expected:
                raise ValueError(f'changed predecessor input {name}')
    source = {str(path.relative_to(root)): sha(path)
              for path in sorted((root / 'tee/boundary/src').rglob('*.rs'))}
    encoded = json.dumps(source, sort_keys=True, separators=(',', ':')).encode()
    if hashlib.sha256(encoded).hexdigest() != parent['production_boundary_tree_sha256']:
        raise ValueError('changed boundary under the population proof')
    for name, expected in parent['tools_sha256'].items():
        if sha(verus.parent / name) != expected:
            raise ValueError(f'changed verifier input {name}')
    driver = load_module(root / RESPONDER / 'check.py', 'responder')
    support = (RESPONDER / 'check.py', RESPONDER / 'application.rs', COVERAGE / 'mass.rs',
               COVERAGE / 'examples.py', Path('tee/boundary/src/finite_oracle.rs'))
    file_paths = {str(name): root / name for name in support}
    file_paths.update({str(LEAF / f): HERE / f for f in ('check.py', 'tickets.rs')})
    pins = {name: sha(path) for name, path in file_paths.items()}
    with tempfile.TemporaryDirectory(prefix='retained-tickets-') as tmp:
        work = Path(tmp)
        lib = driver.stage(root, work)
        staged = lib.parent / 'tickets.rs'
        shutil.copyfile(HERE / 'tickets.rs', staged)
        if sha(staged) != pins[str(LEAF / 'tickets.rs')]:
            raise ValueError('ticket source changed during staging')
        with lib.open('a') as handle:
            handle.write('\npub mod tickets;\n')
        flags = driver.cmd(verus)
        count = driver.strict([*flags, '--no-cheating', lib], work)
        if count <= parent['strict_join']:
            raise ValueError('new ticket obligations were not verified')
        print(f'{count} strict results including the measured responder', file=sys.stderr, flush=True)
        controls = {}
        for name, function, old, new in CONTROLS:
            case = name, 'tickets', 'tickets', function, old, new
            controls[name] = driver.rejected(lib, work, flags, case)
            print(f'rejected {name}', file=sys.stderr, flush=True)
    if pins != {name: sha(path) for name, path in file_paths.items()}:
        raise ValueError('verification inputs changed during replay')
    return {'schema': 'fresh-responder-tickets/v1', 'parents_sha256': PARENTS,
            'inputs_sha256': pins, 'tools_sha256': parent['tools_sha256'],
            'production_boundary_tree_sha256': parent['production_boundary_tree_sha256'],
            'strict_join': count, 'semantic_controls': controls, 'example': worked_threshold(root),
            'scope': {'unit': 'integer weights of ideal trial rows',
                      'ownership': 'tickets::ownership', 'bound': 'tickets::required_retained',
                      'selection': 'prefer a retained current witness if one exists on the matched run',
                      'production_issuer_granted': False, 'physical_peer_correspondence_proved': False,
                      'production_allowances': None}}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'),
                        required=not os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    record = verify(args.root.resolve(), args.verus.resolve())
    out = json.dumps(record, sort_keys=True, indent=2) + '\n'
    if args.check and out != (HERE / 'evidence.json').read_text():
        raise ValueError('retained-ticket receipt differs')
    sys.stdout.write(out)

if __name__ == '__main__':
    main()
