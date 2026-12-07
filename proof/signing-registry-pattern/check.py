#!/usr/bin/env python3
"""Replay the registry alarm and adaptive application bound after equality projection."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / 'proof/receipt-owner-advantage'
SHARP = ROOT / 'proof/application-issuance-coupling'
OVERLAP = ROOT / 'proof/ideal-attestation/header_overlap.rs'
TOOLS = ROOT / 'proof/offer-qualification/check.py'
PINS = {str((PARENT / 'evidence.json').relative_to(ROOT)): '7bf1b71ca176dbe237dae592823929c302c8f6aba8add20bbd26f9cfc7aa067e',
        str((SHARP / 'evidence.json').relative_to(ROOT)): '3e49bc611040ee367adc76fb12e8661eadc79ef51e9f6727ecf3e4ce0deee082'}
CONTROLS = (
    ('collapse distinct signer identities', 'signing_pattern', 'tables',
     'let k=label(keys(ts),i);', 'let k=0int;'),
    ('collapse distinct signed inputs', 'signing_pattern', 'tables',
     'let m=label(inputs(ts),i);', 'let m=0int;'),
    ('invert a verification answer', 'signing_pattern', 'tables',
     'raw.len(),sig.len(),answer)', 'raw.len(),sig.len(),!answer)'),
    ('name an earlier item by a later occurrence', 'signing_pattern', 'at',
     'xs.index_of_first(xs[i]).unwrap()', 'xs.index_of_last(xs[i]).unwrap()'),
    ('omit pattern discrepancy', 'signing_pattern_advantage', 'application',
     '+cmp::excess_sum(a,b,a);', '+0nat;'),
    ('credit an uncertified source population', 'signing_pattern_advantage', 'partial_application',
     'overlap::covered(projected(raw::trace_law(ts,records)),known),', 'true,'),
)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def stage(w):
    for name, pin in PINS.items():
        p = ROOT / name
        if sha(p) != pin:
            raise ValueError('different parent ' + name)
        record = json.loads(p.read_bytes())
        for field in ('inputs_sha256','parents_sha256'):
            for source, value in record[field].items():
                if sha(ROOT / source) != value:
                    raise ValueError('different predecessor input ' + source)
    lib = runpy.run_path(str(PARENT / 'check.py'))['stage'](w)
    parent = json.loads((PARENT / 'evidence.json').read_bytes())
    for name, pin in parent['staged_modules_sha256'].items():
        if sha(lib.with_name(name)) != pin:
            raise ValueError('different adaptive experiment module ' + name)
    for article, filename in ((OVERLAP,'registry_overlap.rs'),(SHARP/'law.rs','registry_variation.rs'),
                              (HERE/'pattern.rs','signing_pattern.rs'),(HERE/'advantage.rs','signing_pattern_advantage.rs')):
        shutil.copyfile(article,lib.with_name(filename))
    with lib.open('a') as out:
        out.write('\nextern crate self as confined_boundary;\n#[path="registry_overlap.rs"] pub mod issuer_overlap;\n'
                  'include!("registry_variation.rs");\npub mod signing_pattern;\npub mod signing_pattern_advantage;\n')
    return lib


def verify(verus, w):
    lib = stage(w)
    prior = json.loads((PARENT / 'evidence.json').read_bytes())
    for name, pin in prior['tools_sha256'].items():
        if sha(verus.parent / name) != pin:
            raise ValueError('different tool ' + name)
    runner = runpy.run_path(str(TOOLS))
    flags = [verus,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','60']
    count = runner['strict']([*flags,'--no-cheating',lib],w)
    controls = {}
    for title, module, function, old, new in CONTROLS:
        file = lib.with_name(module+'.rs')
        original = file.read_text()
        file.write_text(runner['once'](original,old,new))
        try:
            rc, log = runner['capture']([*flags,'--verify-only-module',module,'--verify-function','*'+function,lib],w,ok=False)
        finally:
            file.write_text(original)
        if (not rc or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',log,re.M)
                or module+'.rs:' not in log or re.search(r'timed out|timeout|rlimit|error\[E',log,re.I)
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)):
            raise ValueError('unexpected negative control result for '+title+'\n'+log)
        controls[title] = function
    files = [Path(__file__),HERE/'advantage.rs',HERE/'pattern.rs',PARENT/'check.py',PARENT/'registry_law.rs',
             SHARP/'law.rs',OVERLAP,TOOLS,ROOT/'tee/boundary/src/receipt_public_law.rs']
    return {'schema':1,'parents_sha256':PINS,'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'tools_sha256':prior['tools_sha256'],'strict_verus_obligations':count,'semantic_controls':controls,
            'projected_event':'receipt_registry_law::loses','observer':'binding_experiment::score',
            'theorems':['prefix','preserves_missing','application','contraction','partial_application','distinct_roots'],
            'observed_fields':['operation order','signer equality','signed input equality','signed input length',
                               'signature length','verification result'],
            'allows_different_key_types':True,'requires_faithful_online_game_realization':True}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if args.verus is None:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='signing-pattern-') as tmp:
        print(json.dumps(verify(args.verus.resolve(),Path(tmp)),sort_keys=True,indent=2))
