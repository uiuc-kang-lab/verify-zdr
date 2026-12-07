"""Check the executable public end notification on the addressed activation buffer."""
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
    receipts = [PROOF/'padded-simulator-reader/evidence.json',HERE/'evidence.json']
    for receipt in receipts:
        for name,pin in json.loads(receipt.read_bytes())['inputs_sha256'].items():
            if digest(ROOT/name)!=pin:
                raise ValueError(name)
    src=work/'src'
    lib=src/'lib.rs'
    inputs.extend([*receipts,HERE/'mirror-check.py'])
    paths=[JOINT/'application.rs',JOINT/'ideal.rs',PROOF/'shared-responder-v2/forward.rs',JOINT/'network_ideal.rs',
           PROOF/'padded-simulator-reader/reader.rs',PROOF/'padded-simulator-reader/driver.rs',
           PROOF/'padded-simulator-traffic/generator.rs',PROOF/'padded-delivery-receipt/receipt.rs',
           PROOF/'padded-channel-operations/operations.rs',HERE/'activation.rs',HERE/'mirror.rs']
    env=PROOF/'ideal-attestation/joint_environment.rs'
    game=PROOF/'ideal-attestation/joint_game.rs'
    text=lib.read_text()
    if text.count(str(env))!=1:
        raise ValueError('joint game module')
    lib.write_text(text.replace(str(env),str(game)))
    inputs.extend([game,PROOF/'ideal-attestation/joint_routing.rs'])
    with lib.open('a') as out:
        for path in paths:
            out.write(f'#[path="{path}"] pub mod {path.stem};\n')
            inputs.append(path)
    pins = {str(p.relative_to(ROOT)):digest(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','30',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,capture_output=True,timeout=360)
    good = verify(['--verify-only-module','mirror'] if focus else ['--no-cheating','--compile'])
    tally = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not tally:
        raise ValueError(good.stdout+good.stderr)
    if focus:
        return int(tally[1])
    file = src/'mirror_change.rs'
    lib.write_text(lib.read_text().replace(str(HERE/'mirror.rs'),str(file)))
    original=(HERE/'mirror.rs').read_text()
    controls=[('skip_local_end','let poll=frame.read(owner,phase,budget);','let poll=frame.read(owner,phase,0);')]
    for name,old,new in controls:
        if original.count(old)!=1:
            raise ValueError(name)
        file.write_text(original.replace(old,new))
        bad=verify(['--verify-only-module','mirror','--verify-function','observe'])
        report=bad.stdout+bad.stderr
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',report,re.M) or re.search(r'resource limit|timed out|internal error|error\[E',report,re.I):
            raise ValueError(name+report)
    if any(digest(ROOT/k)!=v for k,v in pins.items()) or any(digest(p)!=v for p,v in artifacts.items()):
        raise ValueError('inputs changed during verification')
    return {'verified':int(tally[1]),'rejected_changes':[r[0] for r in controls],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
