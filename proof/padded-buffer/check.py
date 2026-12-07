"""Verify the caller-owned padding operations with the production record validators."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'padded-record'))
from check import sha,PINS


def verify(work):
    codec=HERE.parent/'padded-record/codec.rs'
    records=ROOT/'tee/boundary/src/records.rs'
    prior=json.loads((HERE.parent/'padded-record/evidence.json').read_bytes())
    native=json.loads((HERE.parent/'padded-transport-replay/evidence.json').read_bytes())
    verus=Path(os.environ['ZDR_VERUS'])
    pins=json.loads(PINS.read_bytes())['tools_sha256']
    if sha(codec)!=prior['codec_sha256'] or sha(records)!=native['source_sha256']['tee/boundary/src/records.rs']:
        raise ValueError('different codec or original validator')
    if any(sha(verus.parent/n)!=v for n,v in pins.items()):
        raise ValueError('different verifier')
    src=HERE/'buffer.rs'
    for p in [src,records,codec]:
        path=work/p.relative_to(ROOT)
        path.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(p,path)
    target=work/src.relative_to(ROOT)
    original=target.read_text()
    flags=[verus,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--out-dir',work]
    def run(extra):
        return subprocess.run([*flags,*extra,target],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout)
    controls=[('Direction::accepts','records::validate_response(r,&id,cap','records::validate_response(r,&[0;8],cap'),
              ('encode_into','record[i-4]}else{0}','record[i-4]}else{1}')]
    for fn,old,new in controls:
        if original.count(old)!=1: raise ValueError(old)
        target.write_text(original.replace(old,new))
        bad=run(['--verify-root','--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (postcondition not satisfied|invariant not satisfied|assertion failed)',bad.stdout,re.M):
            raise ValueError(bad.stdout)
    return {'verified':int(count[1]),'rejected_changes':['substitute_request_id','leave_nonzero_fill'],
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in [src,records,codec,Path(__file__)]}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp)),indent=2,sort_keys=True))
