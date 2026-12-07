"""Verify delivery of the selected one-request handler result on the original Noise endpoints."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from stage_delivery import HERE, once, prepare

PARENT = HERE.parent / 'approved-issuer-transport/evidence.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(source,work):
    parent=json.loads(PARENT.read_bytes())
    verus=Path(os.environ['ZDR_VERUS'])
    if any(sha(verus.parent/n)!=pin for n,pin in parent['tools_sha256'].items()):
        raise ValueError('different verifier')
    prepare(source,work)
    lib=work/'lib.rs'
    flags=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout)
    path=work/'exchange.rs'
    initial=path.read_text()
    controls={}
    for name,old,new in (
            ('return status byte as part of body','&received[10..]','&received[9..]'),
            ('pass a different request to the handler','handler,&cipher,&mut decoded','handler,&q,&mut decoded'),
            ('skip opening the encrypted response','let code=waiting.finish(wire,&mut received).unwrap();','let code=0u8;')):
        path.write_text(once(initial,old,new))
        try:
            bad=run(['--verify-only-module','exchange','--verify-function','Pair::deliver'])
        finally:
            path.write_text(initial)
        errors=re.findall(r'^error: (precondition not satisfied|postcondition not satisfied|assertion failed)$',bad.stdout,re.M)
        if (not bad.returncode or not errors or 'exchange.rs:' not in bad.stdout or
                not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout) or
                re.search('resource limit|timed out|internal error|error\\[E',bad.stdout,re.I)):
            raise ValueError(name+'\n'+bad.stdout)
        controls[name]=sorted(set(errors))
    return {'parent_sha256':sha(PARENT),'strict_verified':int(count[1]),'semantic_controls':controls,
            'source_sha256':{n:sha(HERE/n) for n in ('stage_delivery.py','application.rs.in','check_delivery.py')},
            'staged_modules_sha256':{p.name:sha(p) for p in sorted(work.glob('*.rs'))}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(args.registered_src,Path(work)),sort_keys=True,indent=2))
