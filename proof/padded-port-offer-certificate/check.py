"""Qualify full sampled mass for launch and addressed offer reads."""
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
PROOF=HERE.parent
ROOT=PROOF.parent
PORT=PROOF/'padded-simulator-port'
JOINT=PROOF/'padded-joint-schedule'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports,cache,work,focus):
    deps,inputs,assets=runpy.run_path(str(PORT/'check.py'))['stage'](exports,cache,work)
    receipts=[JOINT/'bound-evidence.json',PROOF/'padded-simulator-port-bound/evidence.json']
    if not focus:receipts.append(PORT/'evidence.json')
    for path in receipts:
        for name,pin in json.loads(path.read_bytes())['inputs_sha256'].items():
            if sha(ROOT/name)!=pin:raise ValueError(name)
    src=work/'src';lib=src/'lib.rs'
    with (src/'server.rs').open('a') as sink:sink.write((HERE/'encoded.in').read_text())
    inputs.append(HERE/'encoded.in')
    for path in [JOINT/'bound.rs',PROOF/'padded-simulator-port-bound/weighted.rs',HERE/'certificate.rs']:
        shutil.copyfile(path,src/path.name);inputs.append(path)
        with lib.open('a') as sink:sink.write(f'pub mod {path.stem};\n')
    inputs.extend([*receipts,HERE/'check.py'])
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','40',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=650)
    good=verify(['--verify-only-module','certificate'] if focus else ['--no-cheating','--compile'])
    result=re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not result:raise ValueError(good.stdout[-6500:])
    if focus:return int(result[1])
    mutations=[('ignore_issuer_nonce','encoded','context==ent.context && nonce==ent.nonce','context==ent.context'),
               ('reuse_socket_zero_after_second_launch','script_region','if h.len()==1{0}else{1}','if h.len()==1{0}else{0}')]
    file=src/'certificate.rs';original=file.read_text()
    for label,fn,before,after in mutations:
        if original.count(before)!=1:raise ValueError(label)
        file.write_text(original.replace(before,after))
        bad=verify(['--verify-only-module','certificate','--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+'\n'+bad.stdout[-5000:])
        file.write_text(original)
    if any(sha(ROOT/p)!=h for p,h in pins.items()) or any(sha(p)!=h for p,h in assets.items()):
        raise ValueError('inputs changed')
    return {'verified':int(result[1]),'rejected_changes':[v[0] for v in mutations],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
