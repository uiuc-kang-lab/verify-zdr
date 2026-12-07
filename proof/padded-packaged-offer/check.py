"""Verify the fixed padded native approval entry and reject selection of the legacy domain."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import build

HERE = build.HERE
ROOT = build.ROOT


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(work):
    exe = Path(os.environ['ZDR_VERUS']).resolve()
    parent = HERE.parent / 'packaged-offer/evidence.json'
    for name,pin in json.loads(parent.read_bytes())['tools_sha256'].items():
        if sha(exe.parent / name) != pin:
            raise ValueError(name)
    entry = build.stage(work)
    args = [exe,'--crate-type','lib','--crate-name','confined_boundary','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def run(opts):
        return subprocess.run([*args,*opts,entry],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1200)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not count:raise ValueError(good.stdout[-5000:])
    preimage=entry.with_name('preimage.rs')
    padded=preimage.read_bytes()
    preimage.write_bytes((ROOT/'tee/boundary/src/preimage.rs').read_bytes())
    bad=run(['--verify-only-module','padded_policy','--verify-function','verify'])
    if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
        raise ValueError(bad.stdout[-5000:])
    preimage.write_bytes(padded)
    source=entry.with_name('padded_policy.rs')
    original=source.read_text()
    source.write_text(build.profile.once(original,'noise,policy,nonce,offer,first','noise,policy,[0u8;32],offer,first'))
    bad=run(['--verify-only-module','padded_policy','--verify-function','verify'])
    if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
        raise ValueError(bad.stdout[-5000:])
    source.write_text(original)
    paths=[HERE/'build.py',HERE/'domain.rs',HERE/'check.py',ROOT/'tee/release/padded_qualification.py',
           ROOT/'tee/release/test_padded_qualification.py',parent,HERE.parent/'padded-profile-binding/evidence.json',
           HERE.parent/'padded-profile-binding/stage.py',HERE.parent/'packaged-offer/build_helper.py',ROOT/'tee/Cargo.lock',
           ROOT/'tee/nitro/src/verify.rs',ROOT/'tee/nitro/aws-root.der']
    for item in ['packaged-offer/evidence.json','offer-policy-fields/evidence.json','offer-qualification/evidence.json']:
        paths += [ROOT/f for f in json.loads((HERE.parent/item).read_bytes())['inputs_sha256']]
    paths+=list((ROOT/'tee/boundary/src').glob('*.rs'))
    return {'strict_verified':int(count[1]),'rejected_changes':['legacy_domain','wrong_challenge'],
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in paths},
            'staged_sha256':{p.name:sha(p) for p in entry.parent.glob('*.rs')}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)),indent=2,sort_keys=True))
