"""Check the actual tagged fragment operation on a retained application session."""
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


def stage(exports,cache,work):
    deps,inputs,assets=runpy.run_path(str(HERE/'port_stage.py'))['stage'](exports,cache,work)
    session=PROOF/'padded-simulator-session'
    receipts=[session/'evidence.json',PORT/'evidence.json']
    for path in receipts:
        for name,pin in json.loads(path.read_bytes())['inputs_sha256'].items():
            if sha(ROOT/name)!=pin:raise ValueError(name)
    src=work/'src'
    for name,extension in [('client',session/'client.in'),('activation',session/'buffer.in')]:
        with (src/(name+'.rs')).open('a') as out:out.write(extension.read_text())
        inputs.append(extension)
    with (src/'flights.rs').open('a') as out:out.write('pub mod session;\n')
    directory=src/'flights'
    directory.mkdir()
    shutil.copyfile(session/'session.rs',directory/'session.rs')
    with (directory/'session.rs').open('a') as out:out.write('pub mod lane;\n')
    child=directory/'session';child.mkdir()
    shutil.copyfile(HERE/'lane.rs',child/'lane.rs')
    inputs.extend([session/'session.rs',HERE/'lane.rs',HERE/'row.rs'])
    shutil.copyfile(HERE/'row.rs',src/'session_row.rs')
    with (src/'lib.rs').open('a') as out:out.write('pub mod session_row;\n')
    # Expose cursor facts already guaranteed by Buffer::read on this same call.
    portfile=src/'port.rs';code=portfile.read_text()
    anchor='&&& final(b).valid() && final(b).wire()==old(b).wire()'
    if code.count(anchor)!=1:raise ValueError('port frame contract')
    portfile.write_text(code.replace(anchor,anchor+"""
        &&& final(b).owner()==old(b).owner() && final(b).phase()==old(b).phase()
        &&& hit ==> final(b).offset()==(if old(b).wire().len()-k.offset<k.budget {old(b).wire().len()}else{(k.offset+k.budget) as nat})
    """))
    lib=src/'lib.rs'
    inputs.extend([*receipts,HERE/'check.py'])
    return deps,inputs,assets


def check(exports,cache,work,focus):
    deps,inputs,assets=stage(exports,cache,work)
    src=work/'src';lib=src/'lib.rs';child=src/'flights/session'
    pins={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','40',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=650)
    good=verify(['--verify-only-module','flights::session::lane','--verify-only-module','session_row','--verify-only-module','port'] if focus else ['--no-cheating','--compile'])
    result=re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not result:raise ValueError(good.stdout[-6500:])
    if focus:return int(result[1])
    mutations=[
        (child/'lane.rs','flights::session::lane','advance_response_on_wrong_offset','read','if self.response.is_none() && k.offset==0','if self.response.is_none()'),
        (child/'lane.rs','flights::session::lane','return_request_to_response_read','read','if k.phase==3 {if let Some(q)','if k.phase==4 {if let Some(q)'),
        (src/'session_row.rs','session_row','drop_request_key_binding','first','q.left().transport().send_key()==k.0 && slots::agrees','slots::agrees'),
    ]
    for file,module,label,fn,before,after in mutations:
        original=file.read_text()
        if original.count(before)!=1:raise ValueError(label)
        file.write_text(original.replace(before,after))
        bad=verify(['--verify-only-module',module,'--verify-function',fn])
        if bad.returncode!=1 or re.search(r"resource limit|timed out|internal error|error\[E",bad.stdout,re.I) or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+'\n'+bad.stdout[-5000:])
        file.write_text(original)
    if any(sha(ROOT/p)!=h for p,h in pins.items()) or any(sha(p)!=h for p,h in assets.items()):
        raise ValueError('inputs changed')
    return {'verified':int(result[1]),'rejected_changes':[v[2] for v in mutations],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
