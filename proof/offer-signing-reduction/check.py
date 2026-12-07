#!/usr/bin/env python3
"""Replay the ordered offer-check embedding into the certified signing game."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ORIGIN = ROOT / 'proof/offer-signing-history'
GAME = ROOT / 'proof/certified-signing-game'
PARENTS = {ORIGIN / 'evidence.json': '513a411402c5d6242e2a76793fcc61e869f573dac3b78161b17e3e60778e6d95',
           GAME / 'evidence.json': 'c648880745b0fc772899801cbb1e341ecba60dd182dc455cd407e12d377980ec'}
CONTROLS = (
    ('use the final log for an earlier lookup', 'causal', '!issued(events,j,id(c.key),c.message)',
     '!issued(events,events.len() as int,id(c.key),c.message)'),
    ('lookup under another message', 'table_correspondence', '!t.history.contains((id(c.key),c.message))',
     '!t.history.contains((id(c.key),c.signature))'),
    ('erase earlier missing event at enrollment', 'table_correspondence', 'monitored:t.monitored.insert(key), ..t',
     'monitored:t.monitored.insert(key), missing:false, ..t'),
    ('check enrollment of parent instead of subject', 'follow', 'id(subject::subject_key(calls[i].message)))',
     'id(calls[i].key))'),
    ('omit final report check from the embedding', 'follow', '0<=i<calls.len() ==> 0<=#[trigger] positions[i]',
     '0<=i<calls.len()-1 ==> 0<=#[trigger] positions[i]'),
)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def run(verus, directory):
    stager = ROOT / 'proof/offer-qualification/check.py'
    offer = module('offer', stager)
    history = module('history_checks', ORIGIN / 'check.py')
    for path, expected in PARENTS.items():
        if offer.sha(path) != expected:
            raise ValueError('different signing proof ' + str(path))
    origin = json.loads((ORIGIN / 'evidence.json').read_bytes())
    game = json.loads((GAME / 'evidence.json').read_bytes())
    for receipt in (origin, game):
        for path, digest in receipt['inputs_sha256'].items():
            if offer.sha(ROOT / path) != digest:
                raise ValueError('different source ' + path)
    for name, digest in origin['tools_sha256'].items():
        if offer.sha(verus.parent / name) != digest:
            raise ValueError('different verifier ' + name)
    game_check = module('signing_game', GAME / 'check.py')
    # Both the shared primitive declarations and exact registry process contribute to this hash.
    game_result = game['games']['registry']
    model = game_check.model('registry')
    if hashlib.sha256(model.encode()).hexdigest() != game_result['model_sha256']:
        raise ValueError('different game process')
    lib = offer.stage(directory)
    staged = json.loads((ROOT / 'proof/offer-qualification/evidence.json').read_bytes())
    for name, expected in staged['staged_boundary_sha256'].items():
        if offer.sha(lib.parent / name) != expected:
            raise ValueError('different boundary ' + name)
    modules = {**history.MODULES, 'signing_registry': HERE / 'registry.rs'}
    for name, path in modules.items():
        shutil.copyfile(path, lib.with_name(name + '.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    args = [verus, '--crate-type', 'lib', '--num-threads', '4', '--rlimit', '60', '--triggers-mode', 'silent']
    count = offer.strict([*args, '--no-cheating', lib], directory)
    article = lib.with_name('signing_registry.rs')
    original = article.read_text()
    controls = {}
    for name, function, old, new in CONTROLS:
        article.write_text(offer.once(original, old, new))
        try:
            status, log = offer.capture([*args, '--verify-only-module', 'signing_registry', '--verify-function',
                                         '*' + function, lib], directory, ok=False)
        finally:
            article.write_text(original)
        if (not status or not re.search(r'^error: (postcondition not satisfied|assertion failed)', log, re.M)
                or 'signing_registry.rs:' not in log or re.search(r'timeout|timed out|rlimit|error\[E', log, re.I)):
            raise ValueError('unexpected semantic control result for ' + name + '\n' + log)
        controls[name] = function
    files = [Path(__file__), HERE / 'registry.rs', GAME / 'registry.cv', GAME / 'pki.cvl', stager]
    return {'schema': 1, 'parents_sha256': {str(p.relative_to(ROOT)): h for p, h in PARENTS.items()},
            'inputs_sha256': {str(p.relative_to(ROOT)): offer.sha(p) for p in files}, 'client_sha256': origin['client_sha256'],
            'source_theorem': 'approved_offer_origin', 'theorems': ['approved_offer_registry', 'causal', 'table_correspondence'],
            'registry': game_result, 'strict_verus_obligations': count, 'semantic_controls': controls,
            'requires_accurate_ordered_online_embedding': True, 'requires_consistent_key_identity_and_enrollment': True}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = cli.parse_args()
    if args.verus is None:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='offer-signing-registry-') as work:
        print(json.dumps(run(args.verus.resolve(), Path(work)), indent=2, sort_keys=True))
