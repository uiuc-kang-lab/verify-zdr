"""Qualify an empty-input split and the exact independent uniform two-word law."""
import hashlib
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
HKDF=HERE.parent/'packet-hkdf-prf'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(exports,work):
    record=HKDF/'evidence.json'
    prior=json.loads(record.read_bytes())
    for tab in [prior['inputs_sha256'],prior['strict']['actual_sources_sha256']]:
        for f,pin in tab.items():
            if sha(ROOT/f)!=pin:raise ValueError(f)
    lower=HERE.parent/'padded-packet-submission/evidence.json'
    auth=json.loads(lower.read_bytes())
    verifier=Path(os.environ['ZDR_VERUS']).resolve()
    for where,values in [(exports,auth['confined_boundary_exports']),(verifier.parent,auth['tools_sha256'])]:
        for f,pin in values.items():
            if sha(where/f)!=pin:raise ValueError(f)
    lib=work/'lib.rs'
    lib.write_text('pub use confined_boundary::{challenge_sampling as finite,noise_nk as noise};\npub mod reduction;pub mod split_law;\n')
    shutil.copyfile(HKDF/'reduction.rs',work/'reduction.rs')
    shutil.copyfile(HERE/'split_law.rs',work/'split_law.rs')
    inputs=[record,HKDF/'reduction.rs',lower,HERE/'check.py',HERE/'split_law.rs']
    return lib,inputs


def verify(exports,work):
    lib,pins=stage(exports,work)
    flags=[os.environ['ZDR_VERUS'],'--num-threads','1','--rlimit','24','--crate-type','rlib','--triggers-mode','silent',
           '--import',f'confined_boundary={exports}/confined_boundary.vir','--extern',f'confined_boundary={exports}/libconfined_boundary.rlib']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout[-6500:])
    article=work/'split_law.rs'
    original=article.read_text()
    changes=[('reuse_request_word','ideal_rows','detect(v,(word(i),word(j)))','detect(v,(word(i),word(i)))'),
             ('charge_only_extraction','bound','<=extract_gap(mac,v)+expand_gap(mac,v)','<=extract_gap(mac,v)'),
             ('swap_service_key_roles','source','else{(pair.1,pair.0)}','else{pair}')]
    for label,fn,a,b in changes:
        if original.count(a)!=1:raise ValueError(label)
        article.write_text(original.replace(a,b))
        bad=run(['--verify-only-module','split_law','--verify-function',fn])
        if bad.returncode!=1 or not re.search('^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+bad.stdout[-2200:])
    return dict(verified=int(count[1]),rejected_changes=[r[0] for r in changes],
                inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in pins})

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
