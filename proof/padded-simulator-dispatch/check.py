"""Replay the full-action world with the public reader and actual offer fallback."""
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
    receipts=[PROOF/'padded-simulator-offer/evidence.json',PROOF/'padded-simulator-reader/evidence.json']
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
             PROOF/'padded-simulator-reader/reader.rs',PROOF/'padded-simulator-offer/offer.rs',HERE/'dispatch.rs']
    for path in modules:
        module='offer_buffer' if path.name=='offer.rs' else path.stem
        shutil.copyfile(path,src/(module+'.rs'))
        with lib.open('a') as out:out.write(f'pub mod {module};\n')
        inputs.append(path)
    lock=PROOF/'shared-responder-v2/late-private-qualified-exports.json'
    inputs.append(lock)
    for crate in ['issued_outputs','issued_inputs','query_driver','wire_origin','application_frame']:
        for name,flag in [(crate+'.vir','--import'),('lib'+crate+'.rlib','--extern')]:
            path=boundary/name
            if digest(path)!=json.loads(lock.read_bytes())[name]:raise ValueError(name)
            deps.extend([flag,f'{crate}={path}'])
            artifacts[path]=digest(path)
    pins = {str(p.relative_to(ROOT)):digest(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','30',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,capture_output=True,timeout=360)
    good = verify(['--verify-only-module','dispatch'] if focus else ['--no-cheating','--compile'])
    tally = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not tally:
        raise ValueError(good.stdout+good.stderr)
    if focus:
        return int(tally[1])
    file=src/'dispatch.rs';orig=file.read_text()
    controls=[
        ('run_unresolved_flight','advance','&& l.2.c[q.address as int].phase!=0','&& l.2.c[q.address as int].phase>1'),
        ('skip_offer_association','advance','l.0[i as int].history.offer==o::accepted(Some((i as usize,k)),Some(#[trigger] P::transition(x.0.1,(i as usize,k)).1),rules(i))',
         'o::accepted(Some((i as usize,k)),Some(#[trigger] P::transition(x.0.1,(i as usize,k)).1),rules(i)).is_some()'),
    ]
    for name,fn,old,new in controls:
        if orig.count(old)!=1:
            raise ValueError(name)
        file.write_text(orig.replace(old,new))
        bad=verify(['--verify-only-module','dispatch','--verify-function',fn])
        report=bad.stdout+bad.stderr
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',report,re.M) or re.search(r'resource limit|timed out|internal error|error\[E',report,re.I):
            raise ValueError(name+report)
    if any(digest(ROOT/k)!=v for k,v in pins.items()) or any(digest(p)!=v for p,v in artifacts.items()):
        raise ValueError('inputs changed during verification')
    return {'verified':int(tally[1]),'rejected_changes':[r[0] for r in controls],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
