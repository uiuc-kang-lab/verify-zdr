#!/usr/bin/env python3
"""Replay the adaptive receipt proof and its semantic regression controls."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
spec=importlib.util.spec_from_file_location('receipt_gate_checks',HERE.parent/'attested-receipt/check.py')
checks=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checks)
checks.OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/adaptive-receipt'))

CONTROLS=[
    ('hash-length-only-poll','receipt_demand','self.lo<self.hi','self.lo<=self.hi'),
    ('rewind-cursor','receipt_schedule','receipt_demand::demand(p,transcript::consumed(h,poll.lane),poll.limit)',
     'receipt_demand::demand(p,0,poll.limit)'),
    ('rebind-response-after-first-digest','receipt_schedule',
     '(p.response)(h.take(first_digest(p,h,lane) as int),lane)','(p.response)(h,lane)'),
    ('rehash-cached-ciphertext','receipt_schedule','let fresh=!s.cache.dom().contains(ct);',
     'let fresh=true;'),
    ('eager-response-lookup','receipt_schedule','replies:s.replies,lookups:s.lookups,cache:s.cache,calls:s.calls',
     'replies:s.replies.insert(l,(p.response)(s.view,l)),lookups:s.lookups+1,cache:s.cache,calls:s.calls'),
    ('skip-reached-response-mismatch','receipt_experiment',' || (dx.hashes() && x.received!=y.received)',''),
    ('drop-key-reuse','receipt_experiment','sim::add(self.reused,e.receipt && e.reuse,lane)','self.reused'),
    ('count-repeated-receipt-polls','receipt_experiment','receipts:prev.receipts+w*c.receipts.len()','receipts:prev.receipts+w*c.polls'),
    ('discard-exception-weight','receipt_experiment','if v.history!=model.view || c.unauthorized.len()>0 {w}else{0nat}',
     'if v.history!=model.view || c.unauthorized.len()>0 {1nat}else{0nat}'),
]


def inputs():
    files=checks.fingerprints()
    files[str(Path(__file__).resolve().relative_to(ROOT))]=checks.digest(Path(__file__).resolve())
    return files


def rejected_fixture(src,name,module,function):
    log=checks.OUT/(name+'.log')
    code,output=checks.run(['bash','-c','source scripts/env.sh && exec "$ZDR_VERUS" "$@"','verus',
        '--crate-type','lib','--triggers-mode','silent','--verify-only-module',module,
        '--verify-function',function,str(src/'lib.rs')],log)
    if (not code or not re.search(r'^verification results:: 0 verified, 1 errors?',output,re.M)
            or 'error: postcondition not satisfied' not in output or function+'<' not in output
            or re.search(r'rlimit|timed? ?out|timeout|resource limit|error\[E',output,re.I)):
        raise ValueError(f'Expected the concrete schedule fixture to reject {name}: {log}')
    return {'function':function,'verified':0,'errors':1,'log_sha256':checks.digest(log)}


def control(case):
    name,module,old,new=case
    with tempfile.TemporaryDirectory(prefix='zdr-adaptive-receipt-') as d:
        src=Path(d)/'src'
        shutil.copytree(checks.SRC,src)
        path=src/(module+'.rs')
        source=path.read_text()
        if source.count(old)!=1:
            raise ValueError(f'Mutation anchor changed: {name}')
        path.write_text(source.replace(old,new))
        if name in ('rehash-cached-ciphertext','eager-response-lookup'):
            # These alter executable spec functions used by the same three-poll witness.
            checked=rejected_fixture(src,name,module,'two_attempts_one_digest')
        else:
            checked=checks.verus(src,name,module)
        print(f'Rejected {name}',flush=True)
        return name,checked


def main():
    checks.OUT.mkdir(parents=True,exist_ok=True)
    receipt=checks.OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before=inputs()
    version=subprocess.check_output(['bash','-c','source scripts/env.sh && "$ZDR_VERUS" --version'],cwd=ROOT,text=True)
    print('Verifying the full boundary crate',flush=True)
    good=checks.verus(checks.SRC,'boundary')
    workers=int(os.environ.get('ZDR_RECEIPT_PROOF_JOBS','1'))
    if not 1<=workers<=len(CONTROLS):
        raise ValueError(f'Invalid control worker count: {workers}')
    with ThreadPoolExecutor(max_workers=workers) as pool:
        rejected=dict(pool.map(control,CONTROLS))
    if before!=inputs():
        raise ValueError('Inputs changed during replay')
    receipt.write_text(json.dumps({'schema':1,'verus':version,'inputs':before,'boundary':good,
        'semantic_controls':rejected},indent=2,sort_keys=True)+'\n')
    print(f'{good["verified"]} verified, {len(rejected)} semantic controls rejected. {os.path.relpath(receipt, ROOT)}',flush=True)


if __name__=='__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError,ValueError,subprocess.SubprocessError) as error:
        raise SystemExit(f'Adaptive receipt check failed: {error}')
