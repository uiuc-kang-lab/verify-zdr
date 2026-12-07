"""Qualify response exact-fill ordering against the original addressed receipt schedule."""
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

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
JOINT = PROOF / 'padded-joint-schedule'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(boundary, roster, work, focus):
    deps, inputs, artifacts = runpy.run_path(str(JOINT/'check.py'))['stage'](boundary, roster, work)
    receipts=[PROOF/'padded-joint-schedule/ideal-evidence.json',PROOF/'padded-simulator-reader/evidence.json']
    for receipt in receipts:
        for name,pin in json.loads(receipt.read_bytes())['inputs_sha256'].items():
            if digest(ROOT/name)!=pin:raise ValueError(name)
    src = work/'src'
    lib = src/'lib.rs'
    env = PROOF/'ideal-attestation/joint_environment.rs'
    game = PROOF/'ideal-attestation/joint_game.rs'
    text = lib.read_text()
    if text.count(str(env)) != 1:
        raise ValueError('joint game module')
    lib.write_text(text.replace(str(env), str(game)))
    inputs.extend([*receipts,game,PROOF/'ideal-attestation/joint_routing.rs',HERE/'check.py'])
    modules=[JOINT/'application.rs',JOINT/'ideal.rs',PROOF/'shared-responder-v2/forward.rs',JOINT/'network_ideal.rs',
             PROOF/'padded-simulator-reader/reader.rs',HERE/'order.rs']
    for path in modules:
        module='offer_buffer' if path.name=='offer.rs' else path.stem
        shutil.copyfile(path,src/(module+'.rs'))
        with lib.open('a') as out:out.write(f'pub mod {module};\n')
        inputs.append(path)
    pins = {str(p.relative_to(ROOT)):digest(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','30',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,capture_output=True,timeout=360)
    good = verify(['--verify-only-module','order'] if focus else ['--no-cheating','--compile'])
    tally = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not tally:
        raise ValueError(good.stdout+good.stderr)
    if focus:
        return int(tally[1])
    file=src/'order.rs';orig=file.read_text()
    controls=[
        ('treat_duplicate_as_fresh','receipt',' && !st.queue.1.contains_key(addressed::key(a))',''),
        ('omit_writer_completion','receipt','let returns=fresh(st,l.1,addr) && writer::<D>(st,addr,p,input) &&','let returns=fresh(st,l.1,addr) &&'),
        ('treat_cross_socket_as_same','swap','let differs=q.address==addr.socket && fresh','let differs=fresh'),
    ]
    for name,fn,old,new in controls:
        if orig.count(old)!=1:
            raise ValueError(name)
        file.write_text(orig.replace(old,new))
        bad=verify(['--verify-only-module','order','--verify-function',fn])
        report=bad.stdout+bad.stderr
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',report,re.M) or re.search(r'resource limit|timed out|internal error|error\[E',report,re.I):
            raise ValueError(name+report)
    if any(digest(ROOT/k)!=v for k,v in pins.items()) or any(digest(p)!=v for p,v in artifacts.items()):
        raise ValueError('inputs changed during verification')
    return {'verified':int(tally[1]),'rejected_changes':[r[0] for r in controls],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
