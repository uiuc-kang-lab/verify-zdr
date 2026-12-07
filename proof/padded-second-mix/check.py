"""Check the quota-one HKDF law for a fixed DH input and the original empty handshake seal."""
import importlib.util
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
PARENT=HERE.parent/'padded-split-law'
spec=importlib.util.spec_from_file_location("one_split",PARENT/'check.py')
parent=importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)


def install(lib):
    split=lib.with_name('split_law.rs')
    with split.open('a') as f:f.write('\n#[path="second_mix.rs"] pub mod second_mix;\n')
    shutil.copyfile(HERE/'second_mix.rs',lib.with_name('second_mix.rs'))
    with lib.open('a') as f:f.write('\npub use split_law::second_mix;\n')


def stage(exports,work):
    receipt=PARENT/'evidence.json'
    for f,pin in json.loads(receipt.read_bytes())['inputs_sha256'].items():
        if parent.sha(ROOT/f)!=pin:raise ValueError(f)
    lib,pins=parent.stage(exports,work)
    install(lib)
    return lib,[*pins,receipt,HERE/'check.py',HERE/'second_mix.rs']


def check(exports,work):
    lib,pins=stage(exports,work)
    flags=[os.environ['ZDR_VERUS'],'--num-threads','1','--rlimit','24','--crate-type','rlib','--triggers-mode','silent',
           '--import',f'confined_boundary={exports}/confined_boundary.vir','--extern',f'confined_boundary={exports}/libconfined_boundary.rlib']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout[-4800:])
    path=lib.with_name('second_mix.rs')
    raw=path.read_text()
    controls=[('ignore_dh_input','point','mac(ck,input)','mac(ck,Seq::empty())'),
              ('use_chaining_key_to_seal','reached','public+P::seal_model(keys.1,0','public+P::seal_model(keys.0,0'),
              ('omit_received_ephemeral_from_ad','reached','P::sha(prior+public),Seq::empty())','P::sha(prior),Seq::empty())')]
    for label,method,a,b in controls:
        if raw.count(a)<1:raise ValueError(label)
        path.write_text(raw.replace(a,b,1))
        bad=run(['--verify-only-module','split_law::second_mix','--verify-function',method])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+bad.stdout[-2200:])
    return dict(verified=int(count[1]),rejected_changes=[row[0] for row in controls],
                inputs_sha256={str(p.relative_to(ROOT)):parent.sha(p) for p in pins})

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
