"""Replay the addressed public reader with the qualified joint schedule."""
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
    receipt = PROOF/'padded-simulator-loss/evidence.json'
    for name,pin in json.loads(receipt.read_bytes())['inputs_sha256'].items():
        if digest(ROOT/name) != pin:
            raise ValueError(name)
    src = work/'src'
    lib = src/'lib.rs'
    env = PROOF/'ideal-attestation/joint_environment.rs'
    game = PROOF/'ideal-attestation/joint_game.rs'
    text = lib.read_text()
    if text.count(str(env)) != 1:
        raise ValueError('joint game module')
    lib.write_text(text.replace(str(env), str(game)))
    inputs.extend([receipt,game,PROOF/'ideal-attestation/joint_routing.rs',HERE/'check.py'])
    for path in [JOINT/'application.rs',JOINT/'ideal.rs',PROOF/'shared-responder-v2/forward.rs',
                 JOINT/'network_ideal.rs',JOINT/'population.rs',JOINT/'bound.rs',HERE/'reader.rs',HERE/'rows.rs',PROOF/'padded-simulator-loss/loss.rs',HERE/'residual.rs',HERE/'driver.rs']:
        shutil.copyfile(path,src/path.name)
        with lib.open('a') as out:
            out.write(f'pub mod {path.stem};\n')
        inputs.append(path)
    pins = {str(p.relative_to(ROOT)):digest(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','30',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,capture_output=True,timeout=360)
    good = verify(['--verify-only-module',os.getenv('READER_MODULE','driver')] if focus else ['--no-cheating','--compile'])
    tally = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not tally:
        raise ValueError(good.stdout+good.stderr)
    if focus:
        return int(tally[1])
    file = src/'reader.rs'
    orig = file.read_text()
    controls = [
        ('prioritize_missing_worker_over_zero_budget','exact','if q.budget==0 {','if q.budget==0 && q.address<m.cursors.len() {'),
        ('premature_end_after_header','exact','c.offset==4+offer::word(prefix,0)','c.offset<=4+offer::word(prefix,0)'),
        ('call_port_for_resolved_read','matched','if shortcut(m.0,a).is_some(){None}','if false{None}'),
    ]
    for name,fn,old,new in controls:
        if orig.count(old)!=1:
            raise ValueError(name)
        file.write_text(orig.replace(old,new))
        bad=verify(['--verify-only-module','reader','--verify-function',fn])
        report=bad.stdout+bad.stderr
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',report,re.M) or re.search(r'resource limit|timed out|internal error|error\[E',report,re.I):
            raise ValueError(name+report)
    if any(digest(ROOT/k)!=v for k,v in pins.items()) or any(digest(p)!=v for p,v in artifacts.items()):
        raise ValueError('inputs changed during verification')
    return {'verified':int(tally[1]),'rejected_changes':[r[0] for r in controls],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
