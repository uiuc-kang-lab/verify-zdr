#!/usr/bin/env python3
"""Recheck optimal weighted coverage on the exact predecessor transport types."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = HERE.parent/'application-authentication-coverage'
EVENTS = HERE.parent/'packet-authentication-origin/events.rs'
PARENT_PIN = '28002b6f25afb061a284a863ce93c9de460cd9c2c25b33f952db7cf8c95b8404'
REGISTER = '\n#[path="optimal.rs"] pub mod optimal;\n'
MUTATIONS = (
    ('allow an uncovered eligible edge','weak_duality',
     'represented(ns[i],gs[j]) ==> left(i) || right(j)', 'represented(ns[i],gs[j]) ==> true'),
    ('award credit for a matching other sender','account',
     'n.selected && !local(n)', 'n.selected'),
    ('use game mass on both sides of a column price','weak_duality',
     'gs[j].weight*native_total(ns)', 'gs[j].weight*game_total(gs)'),
    ('infer optimality without attaining the cover','optimal',
     'credit(ns,gs,chosen)==price(ns,gs,left,right),\n    ensures residual',
     'credit(ns,gs,chosen)<=price(ns,gs,left,right),\n    ensures residual'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(verus, work):
    parent_path=PARENT/'evidence.json'
    if sha(parent_path)!=PARENT_PIN:
        raise ValueError('different two-law evidence')
    parent=json.loads(parent_path.read_bytes())
    for name,pin in (parent['inputs_sha256'] | parent['parents_sha256']).items():
        if sha(ROOT/name)!=pin:
            raise ValueError('changed two-law input '+name)
    ancestor=json.loads((HERE.parent/'application-authentication-bound/evidence.json').read_bytes())
    if sha(EVENTS)!=ancestor['staged_modules_sha256']['packet_events.rs']:
        raise ValueError('different ordered typed events')
    if sha(PARENT/'coverage.rs')!=parent['staged_sha256']['coverage_transport.rs']:
        raise ValueError('different original residual or admissibility')
    for name,pin in parent['tools_sha256'].items():
        if sha(verus.parent/name)!=pin:
            raise ValueError('different solver package '+name)

    lib=work/'lib.rs'
    lib.write_text('pub mod packet_events; pub mod coverage_transport;\n')
    shutil.copyfile(EVENTS,work/'packet_events.rs')
    (work/'coverage_transport.rs').write_bytes((PARENT/'coverage.rs').read_bytes()+REGISTER.encode())
    article=work/'optimal.rs'
    shutil.copyfile(HERE/'optimal.rs',article)
    command=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def run(extra):
        p=subprocess.run([*command,*extra,lib],cwd=work,capture_output=True,text=True,timeout=360)
        return p.returncode,p.stdout+p.stderr
    status,log=run(['--no-cheating'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',log,re.M)
    if status or not count or 'partial verification' in log:
        raise ValueError('strict replay failed\n'+log)
    controls={}
    clean=article.read_text()
    for title, function, old, new in MUTATIONS:
        if clean.count(old)!=1:
            raise ValueError('ambiguous mutation '+title)
        article.write_text(clean.replace(old,new))
        try:
            status,log=run(['--verify-only-module','coverage_transport::optimal','--verify-function','*'+function])
        finally:
            article.write_text(clean)
        errors=sorted(set(re.findall(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)))
        if (not status or not errors or 'optimal.rs:' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|time(?:d)?\s*out|internal error',log,re.I)):
            raise ValueError('unexpected semantic mutation result '+title+'\n'+log)
        controls[title]={'function':function,'errors':errors}
    inputs=[p for p in HERE.iterdir() if p.suffix in ('.py','.rs','.md')]
    inputs.extend([PARENT/'evaluate.py',PARENT/'coverage.rs',EVENTS,HERE.parent/'application-authentication-bound/evaluate.py',
                   HERE.parent/'application-authentication-bound/examples.py',HERE.parent/'packet-authentication-cost/cost.py'])
    return {'schema':1,'parents_sha256':{str(parent_path.relative_to(ROOT)):PARENT_PIN},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            'tools_sha256':parent['tools_sha256'],'staged_sha256':{p.name:sha(p) for p in sorted(work.glob('*.rs'))},
            'strict_verus':int(count[1]),'semantic_controls':controls,
            'verified_theorems':['account','weak_duality','optimal','tickets','minimum_bound'],
            'finite_examples':runpy.run_path(str(HERE/'examples.py'))['exercise'](),
            'objective':'minimize unmatched selected grid mass plus associated matching-other-sender grid mass',
            'interpretation':'instance certificate optimal among all admissible associations for the two fixed supplied finite marginals',
            'population_or_cryptographic_assumptions_discharged':False}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    cli.add_argument('--check',action='store_true')
    args=cli.parse_args()
    if not args.verus:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='optimal-authentication-') as tmp:
        result=check(args.verus.resolve(),Path(tmp))
    data=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check and data!=(HERE/'evidence.json').read_text():
        raise SystemExit('different optimality evidence')
    print(data,end='')
