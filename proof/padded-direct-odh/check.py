"""Check the direct-only first-flight bound and public-class applicability audit."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import re

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
BASE=PROOF/'padded-first-odh'

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def stage(work):
    parent=BASE/'evidence.json'
    for name,h in json.loads(parent.read_bytes())['inputs_sha256'].items():
        if sha(ROOT/name)!=h:raise ValueError(name)
    spec=importlib.util.spec_from_file_location('first_stage',BASE/'check.py')
    loader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader)
    verify,flags,deps,source,kdf,pins=loader.stage(work)
    target=work/'direct.rs'
    shutil.copyfile(HERE/'direct.rs',target)
    with (work/'lib.rs').open('a') as f:f.write('pub mod direct;\n')
    pins={str(p.relative_to(ROOT)):sha(p) for p in (HERE/'check.py',HERE/'direct.rs',parent)}
    return verify,flags,deps,source,kdf,pins

def replay(work):
    verify,flags,deps,source,kdf,pins=stage(work)
    count=verify([*deps,'--compile','lib.rs'])
    target=work/'direct.rs';original=target.read_text()
    changes=[('hide_issued_target','one','s.transcript(h,d,g,first::policy(i))==seq![(e::Command::Target(first::initial()),e::Reply::Answer(result))]',
                             's.transcript(h,d,g,first::policy(i))==Seq::empty()'),
             ('waive_dh_extract','finite_bound','p.residual()+k::gap','k::gap')]
    for label,method,before,after in changes:
        if original.count(before)!=1:raise ValueError(before)
        target.write_text(original.replace(before,after))
        result=subprocess.run([*flags[:1],*flags[2:],*deps,'--verify-only-module','direct','--verify-function',method,'lib.rs'],
            cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        if result.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',result.stdout,re.M):
            raise ValueError(label+result.stdout[-1900:])
    if any(sha(ROOT/f)!=h for f,h in pins.items()):raise ValueError('inputs changed during replay')
    return dict(verified=dict(source=source,kdf=kdf,joined=count),rejected_changes=[c[0] for c in changes],inputs_sha256=pins)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as w:
        print(json.dumps(replay(Path(w)),indent=2,sort_keys=True))
