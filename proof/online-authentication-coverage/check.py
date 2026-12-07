#!/usr/bin/env python3
"""Verify the one-cut finite-law association, public output binding and separation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PINS={
    'optimal-authentication-coverage':'2f457ef4be148d07d0db119f46d3b873eae74e8dffbdcf7f784ac0492f88f4a8',
    'packet-authentication-origin':'53bbf6d78e1c6b0e038923a1c51de9a8eaa0429d9eeabc9f85dde05e74dc6fd8',
    'attested-client-session':'56e248d91a24da4afd07a21d0522f7d3a3672d44babc4bfb23f06abc335a36a6',
}
MUTATIONS=(
    ('forget the public reward domination condition','upper','#[trigger] gain(i,j)<=l(i)+r(j)','#[trigger] gain(i,j)>=0'),
    ('discard the unconditioned game column cap','upper','#[trigger] col(n,x,j)<=d(j)','#[trigger] col(n,x,j)>=0'),
    ('claim a nonattaining policy is optimal','optimal','value(n,m,x,gain)==price(n,m,s,d,l,r)',
     'value(n,m,x,gain)<=price(n,m,s,d,l,r)'),
    ('round an exact ticket equality down once more','restore','ensures errors<=scaled_upper/scale_by',
     'ensures errors<scaled_upper/scale_by'),
    ('replace the full conditional product by an upper bound','conditional_reward',
     'd*#[trigger] x(i,j)==booked*','d*#[trigger] x(i,j)<=booked*'),
)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def binding():
    parents={};records={}
    for name,pin in PINS.items():
        path=HERE.parent/name/'evidence.json'
        if sha(path)!=pin: raise ValueError('changed receipt '+name)
        records[name]=json.loads(path.read_bytes())
        parents[str(path.relative_to(ROOT))]=pin
    offline=records['optimal-authentication-coverage']
    for name,pin in (offline['inputs_sha256']|offline['parents_sha256']).items():
        if sha(ROOT/name)!=pin: raise ValueError('changed optimizer input '+name)
    native=HERE.parent/'attested-client-session/session.rs'
    if sha(native)!=records['attested-client-session']['inputs_sha256'][str(native.relative_to(ROOT))]:
        raise ValueError('different delivered client source')
    text=' '.join(native.read_text().split())
    if text.count('effects::frame(h.encrypted_request))+effects::frame(h.receipt)')!=1:
        raise ValueError('different earlier client request in delivered transcript')
    sys.path.insert(0,str(HERE.parent/'noise-packets'))
    import check_dummy_game as cv
    source=cv.generate()
    game=hashlib.sha256(source.encode()).hexdigest()
    if game!=records['packet-authentication-origin']['game']['game_sha256']:
        raise ValueError('different shared-bit game')
    outputs=re.findall(r'event sent_msg_initiator\(([^()]*)\); out\(c_N_init_send, \(counter, ciphertext_data_send, packet_frame\(ciphertext_data_send\)\)\)',
                       ' '.join(source.split()))
    if len(outputs)!=1 or len(outputs[0].split(', '))!=13 or outputs[0].split(', ')[11]!='ciphertext_data_send':
        raise ValueError('request event not tied to the earlier public ciphertext')
    return parents,offline,game


def replay(work,verus):
    parents,offline,game=binding()
    tools=offline['tools_sha256']
    for name,digest in tools.items():
        if sha(verus.parent/name)!=digest: raise ValueError('different verifier tool '+name)
    event=HERE.parent/'packet-authentication-origin/events.rs'
    coverage=HERE.parent/'application-authentication-coverage/coverage.rs'
    if sha(event)!=offline['inputs_sha256'][str(event.relative_to(ROOT))] or sha(coverage)!=offline['inputs_sha256'][str(coverage.relative_to(ROOT))]:
        raise ValueError('different original finite population types')
    shutil.copyfile(event,work/'packet_events.rs')
    (work/'coverage_transport.rs').write_bytes(coverage.read_bytes()+b'\n#[path="online.rs"] pub mod online;\n')
    lib=work/'lib.rs';lib.write_text('pub mod coverage_transport; pub mod packet_events;\n')
    article=work/'online.rs';shutil.copyfile(HERE/'online.rs',article);original=article.read_text()
    flags=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def execute(extra):
        p=subprocess.run([*flags,*extra,lib],cwd=work,text=True,capture_output=True,timeout=360)
        return p.returncode,p.stdout+p.stderr
    rc,log=execute(['--no-cheating'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',log,re.M)
    if rc or not count or 'partial verification' in log: raise ValueError('strict verifier failed\n'+log)
    rejected={}
    for title,function,old,new in MUTATIONS:
        if original.count(old)!=1:raise ValueError('ambiguous negative control '+title)
        article.write_text(original.replace(old,new))
        try:
            rc,log=execute(['--verify-only-module','coverage_transport::online','--verify-function','*'+function])
        finally:
            article.write_text(original)
        errors=sorted(set(re.findall(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)))
        if (not rc or not errors or 'online.rs:' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timeout|timed out|internal error',log,re.I)):
            raise ValueError('unexpected negative control '+title+'\n'+log)
        rejected[title]={'function':function,'errors':errors}
    files=[p for p in HERE.iterdir() if p.suffix in ('.py','.rs','.md')]
    files.extend([coverage,event,HERE.parent/'attested-client-session/session.rs',
                  HERE.parent/'optimal-authentication-coverage/evaluate.py',HERE.parent/'optimal-authentication-coverage/examples.py',
                  HERE.parent/'application-authentication-coverage/evaluate.py',HERE.parent/'noise-packets/check_dummy_game.py'])
    return {'parents_sha256':parents,'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'staged_sha256':{p.name:sha(p) for p in sorted(work.glob('*.rs'))},'tools_sha256':tools,
            'strict_verus':int(count[1]),'semantic_proof_controls':rejected,'game_sha256':game,
            'theorems':['upper','optimal','restore','conditional_reward'],
            'finite_checks':runpy.run_path(str(HERE/'examples.py'))['exercise'](),
            'scope':'one pre-reply public cohort reservation with independent conditional completions',
            'crypto_cost_game_weight':'original complete game weight','new_deployment_assumptions_discharged':False}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'));cli.add_argument('--check',action='store_true')
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='online-authentication-') as temp:
        result=replay(Path(temp),args.verus.resolve())
    data=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check and data!=(HERE/'evidence.json').read_text():raise SystemExit('different one-cut evidence')
    print(data,end='')
